-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Polynomial.Div
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import SixExp.Proofs.Confluent

/-!
# Carry jets before the change of parameter

The differential operator `-(1+X)d/dX` acts on the carry columns just as
`d/dW` acts on the exponential columns. Their first rows agree. Each next
row is obtained from the previous one by this common action, a multiple of
the previous row, and division by a nonzero scalar. Thus their row spaces
agree at every truncation below the characteristic.
-/

public section

namespace SixExp
open Polynomial Finset
variable {F : Type*} [Field F]

section Rows
variable {M : Type*} [AddCommGroup M] [Module F M]

private def rows (F : Type*) [Field F] [Module F M] (a : ℕ → M) (n : ℕ) : Submodule F M :=
  Submodule.span F (a '' (range (n+1) : Set ℕ))

private theorem row_mem (a : ℕ → M) {i n : ℕ} (hi : i ≤ n) : a i ∈ rows F a n :=
  Submodule.subset_span ⟨i, mem_range.mpr (by omega), rfl⟩

private theorem rows_step (D : M →ₗ[F] M) (a : ℕ → M) (n : ℕ)
    (step : ∀ k ≤ n, ∃ α β : F, α ≠ 0 ∧ D (a k) = α • a (k+1) + β • a k) :
    rows F a (n+1) = rows F a n ⊔ (rows F a n).map D := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨k,hk,rfl⟩
    change a k ∈ rows F a n ⊔ (rows F a n).map D
    have hk' : k < n+1+1 := mem_range.mp hk
    rcases (Nat.lt_succ_iff.mp hk').eq_or_lt with rfl | h
    · obtain ⟨α,β,hα,he⟩ := step n le_rfl
      have hn : a n ∈ rows F a n := row_mem a le_rfl
      apply (Submodule.smul_mem_iff _ hα).mp
      rw [eq_sub_of_add_eq he.symm]
      exact Submodule.sub_mem _ (Submodule.mem_sup_right (Submodule.mem_map_of_mem hn))
        (Submodule.mem_sup_left (Submodule.smul_mem _ β hn))
    · exact Submodule.mem_sup_left (row_mem a (Nat.lt_succ_iff.mp h))
  · apply sup_le
    · apply Submodule.span_le.mpr
      rintro _ ⟨i,hi,rfl⟩
      exact row_mem a (Nat.le_of_lt (mem_range.mp hi))
    · apply Submodule.map_le_iff_le_comap.mpr
      apply Submodule.span_le.mpr
      rintro _ ⟨i,hi,rfl⟩
      have hi' := Nat.lt_succ_iff.mp (mem_range.mp hi)
      obtain ⟨α,β,_,he⟩ := step i hi'
      change D (a i) ∈ rows F a (n+1)
      rw [he]
      exact Submodule.add_mem _ (Submodule.smul_mem _ α (row_mem a (by omega)))
        (Submodule.smul_mem _ β (row_mem a (by omega)))

end Rows

private theorem deriv_coeff (f : F[X]) (k : ℕ) :
    ((1+X)*derivative f).coeff k = f.coeff (k+1)*(k+1) + f.coeff k * k := by
  rw [add_mul, one_mul, coeff_add, coeff_derivative]
  cases k with
  | zero => simp
  | succ k => rw [coeff_X_mul, coeff_derivative, Nat.cast_succ]

private theorem carry_vanish (p : ℕ) [CharP F p] (c : F[X])
    (hc : ∀ n : ℕ, 1 ≤ n → n < p → c.coeff n = (-1)^n / n) :
    X^(p-1) ∣ (1+X)*derivative c + 1 := by
  rw [X_pow_dvd_iff]
  intro k hk
  have nz (i : ℕ) (hi : 1 ≤ i) (hip : i < p) : (i:F) ≠ 0 :=
    mt (CharP.cast_eq_zero_iff F p i).mp (Nat.not_dvd_of_pos_of_lt hi hip)
  rw [coeff_add, deriv_coeff, hc (k+1) (by omega) (by omega),
    ← Nat.cast_succ, div_mul_cancel₀ _ (nz (k+1) (by omega) (by omega))]
  by_cases hz : k = 0
  · simp [hz]
  · rw [hc k (by omega) (by omega), div_mul_cancel₀ _ (nz k (by omega) (by omega)),
      coeff_one, ite_eq_right hz, pow_succ]
    ring

private theorem carry_deriv (c : F[X]) (r j : ℕ) :
    (1+X)*derivative ((1+X)^r*c^j) =
      C (r:F)*((1+X)^r*c^j) - C (j:F)*((1+X)^r*c^(j-1)) +
        ((1+X)*derivative c + 1)*(C (j:F)*(1+X)^r*c^(j-1)) := by
  rw [derivative_mul, derivative_pow, derivative_pow, derivative_add,
    derivative_one, derivative_X]
  cases r with
  | zero => simp; ring
  | succ r => rw [Nat.add_sub_cancel, pow_succ]; ring

private noncomputable def raw (c : F[X]) (r : F → ℕ) (k : ℕ) (u : F) (j : ℕ) : F :=
  ((1+X)^r u*c^j).coeff k

private noncomputable def action (r : F → ℕ) : (F → ℕ → F) →ₗ[F] (F → ℕ → F) where
  toFun f u j := -(r u:F) * f u j + (j:F) * f u (j-1)
  map_add' f g := by funext u j; simp; ring
  map_smul' t f := by funext u j; simp; ring

private theorem raw_step (p : ℕ) [CharP F p] (c : F[X]) (r : F → ℕ)
    (hc : ∀ n : ℕ, 1 ≤ n → n < p → c.coeff n = (-1)^n / n)
    (k : ℕ) (hk : k+1 < p) :
    action r (raw c r k) = (-((k:F)+1)) • raw c r (k+1) + (-(k:F)) • raw c r k := by
  funext u j
  have hd := congrArg (fun z : F[X] ↦ z.coeff k) (carry_deriv c (r u) j)
  have hz := X_pow_dvd_iff.mp (dvd_mul_of_dvd_left (carry_vanish p c hc)
    (C (j:F)*(1+X)^r u*c^(j-1))) k (by omega)
  simp only [deriv_coeff, coeff_add, coeff_sub, coeff_C_mul, hz, add_zero] at hd
  simp only [action, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, raw]
  linear_combination hd

private noncomputable def expRow (r : F → ℕ) (k : ℕ) (u : F) (j : ℕ) : F :=
  if j ≤ k then (-(r u:F))^(k-j) / ((k-j).factorial:F) else 0

private theorem exp_step (p : ℕ) [Fact p.Prime] [CharP F p] (r : F → ℕ)
    (k : ℕ) (hk : k+1 < p) :
    action r (expRow r k) = ((k:F)+1) • expRow r (k+1) := by
  funext u j
  change -(r u:F) * expRow r k u j + (j:F) * expRow r k u (j-1) =
    ((k:F)+1) * expRow r (k+1) u j
  have prev : (j:F) * expRow r k u (j-1) = (j:F) * expRow r (k+1) u j := by
    cases j <;> simp [expRow]
  rw [prev]
  by_cases hj : j ≤ k
  · have hfac : ((k-j).factorial:F) ≠ 0 :=
      ((IsUnit.natCast_factorial_iff_of_charP p).mpr (show k-j < p by omega)).ne_zero
    have hn : ((k-j:F)+1) ≠ 0 := by
      rw [← Nat.cast_sub hj, ← Nat.cast_succ]
      exact mt (CharP.cast_eq_zero_iff F p _).mp (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
    simp only [expRow, ite_eq_left hj, ite_eq_left (show j ≤ k+1 by omega),
      show k+1-j = k-j+1 by omega, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ,
      Nat.cast_sub hj, pow_succ]
    field_simp
    ring
  · have hzero : expRow r k u j = 0 := by simp [expRow,hj]
    rw [hzero,mul_zero,zero_add]
    rcases (show k+1 ≤ j by omega).eq_or_lt with he | he
    · rw [← he,Nat.cast_succ]
    · simp [expRow, not_le.mpr he]

private theorem same_rows (p : ℕ) [Fact p.Prime] [CharP F p]
    (c : F[X]) (r : F → ℕ) (hc0 : c.coeff 0 = 0)
    (hc : ∀ n : ℕ, 1 ≤ n → n < p → c.coeff n = (-1)^n / n)
    (H : ℕ) (hH : H < p) : rows F (raw c r) H = rows F (expRow r) H := by
  induction H with
  | zero =>
    have he : raw c r 0 = expRow r 0 := by
      funext u j
      cases j <;> simp [raw,expRow,coeff_zero_eq_eval_zero,← coeff_zero_eq_eval_zero (p := c),hc0]
    simp [rows, he]
  | succ n ih =>
    have hn (k : ℕ) (hk : k ≤ n) : (k:F)+1 ≠ 0 := by
      rw [← Nat.cast_succ]
      exact mt (CharP.cast_eq_zero_iff F p _).mp (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
    rw [rows_step (action r) (raw c r) n (fun k hk ↦
      ⟨_,_,neg_ne_zero.mpr (hn k hk),raw_step p c r hc k (by omega)⟩),
      rows_step (action r) (expRow r) n (fun k hk ↦
      ⟨_,0,hn k hk,by rw [exp_step p r k (by omega), zero_smul,add_zero]⟩),
      ih (by omega)]

private theorem row_test (A : ℕ → F → ℕ → F) (S : Finset F) (d : F → ℕ)
    (target : F → ℕ → F) (H : ℕ) :
    (∃ b : ℕ → F, ∀ u ∈ S, ∀ j ≤ d u,
      (∑ k ∈ range (H+1), b k * A k u j) = target u j) ↔
    ∃ f ∈ rows F A H, ∀ u ∈ S, ∀ j ≤ d u, f u j = target u j := by
  constructor
  · rintro ⟨b,hb⟩
    refine ⟨∑ k ∈ range (H+1), b k • A k,
      (Submodule.mem_span_image_finset_iff_exists_fun' F).mpr ⟨b,rfl⟩,?_⟩
    intro u hu j hj
    simpa only [sum_apply, Pi.smul_apply, smul_eq_mul] using hb u hu j hj
  · rintro ⟨f,hf,h⟩
    obtain ⟨b,rfl⟩ := (Submodule.mem_span_image_finset_iff_exists_fun' F).mp hf
    exact ⟨b,fun u hu j hj ↦ by simpa only [sum_apply, Pi.smul_apply, smul_eq_mul] using h u hu j hj⟩

/-- The exact threshold in the original variable. The node `u` is the negative
of the residue `r u` in the field. Only coefficients of the carry up to
order `p-1` enter, so higher terms can be arbitrary. -/
theorem thm2_2_carry_threshold_proof [DecidableEq F] (p : ℕ) [Fact p.Prime] [CharP F p]
    (S : Finset F) (r d : F → ℕ) (hr : ∀ u ∈ S, u = -(r u:F))
    (hd : ∀ u ∈ S, d u < p) (v : F) (hv : v ∈ S) (H : ℕ) (hH : H < p)
    (c : F[X]) (hc0 : c.coeff 0 = 0)
    (hc : ∀ n : ℕ, 1 ≤ n → n < p → c.coeff n = (-1)^n / n) :
    (∃ b : ℕ → F, ∀ u ∈ S, ∀ j ≤ d u,
      (∑ k ∈ range (H+1), b k * ((1+X)^r u*c^j).coeff k) =
        if u = v ∧ j = d v then 1 else 0) ↔
      (∑ u ∈ S, (d u + 1)) ≤ H + 1 := by
  let target := fun (u : F) (j : ℕ) ↦ if u = v ∧ j = d v then (1:F) else 0
  change (∃ b : ℕ → F, ∀ u ∈ S, ∀ j ≤ d u,
    (∑ k ∈ range (H+1), b k * raw c r k u j) = target u j) ↔ _
  rw [row_test, same_rows p c r hc0 hc H hH, ← row_test,
    ← thm2_2_matrix_threshold_proof p S d hd v hv H hH]
  apply exists_congr
  intro b
  apply forall_congr'
  intro u
  apply forall_congr'
  intro hu
  simp only [expRow, ← hr u hu, target]

end SixExp
