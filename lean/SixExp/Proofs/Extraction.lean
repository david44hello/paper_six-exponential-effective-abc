-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Tactic.Ring
import SixExp.Proofs.CarryJets
import SixExp.Proofs.Carry

/-!
# Universal extraction at the penultimate slot

The change of parameter is `T = z V`. We work in the normalized variable
`V`, where the two updated coordinates are `z(1+V)` and `y+z^p c(V)`.
-/

public section
namespace SixExp
open Finset Polynomial
variable {F : Type*} [Field F]

private noncomputable def jet (b : ℕ → F) (H : ℕ) : F[X] →ₗ[F] F :=
  ∑ k ∈ range (H+1), b k • lcoeff F k

private theorem jet_eval (b : ℕ → F) (H : ℕ) (P : F[X]) :
    jet b H P = ∑ k ∈ range (H+1), b k * P.coeff k := by
  simp [jet,LinearMap.sum_apply]

private theorem jet_scale (b : ℕ → F) (H : ℕ) (x : F) (P : F[X]) :
    jet b H (C x * P) = x * jet b H P := by
  rw [← smul_eq_C_mul, map_smul, smul_eq_mul]

private theorem jet_freeze (p : ℕ) [Fact p.Prime] [CharP F p]
    (b : ℕ → F) (H : ℕ) (hH : H < p) (z : F) (P A : F[X]) :
    jet b H (P * A.comp ((C z * (1+X))^p)) = A.eval (z^p) * jet b H P := by
  have hd : X^p ∣ A.comp ((C z * (1+X))^p) - C (A.eval (z^p)) := by
    obtain ⟨q,hq⟩ := X_sub_C_dvd_sub_C_eval (p := A) (a := z^p)
    have he := congrArg (fun R : F[X] ↦ R.comp ((C z*(1+X))^p)) hq
    simp only [sub_comp,C_comp,mul_comp,X_comp] at he
    rw [he]
    apply dvd_mul_of_dvd_left
    rw [mul_pow, add_pow_char _ _ p, one_pow, C_pow]
    exact ⟨C z^p, by ring⟩
  rw [← jet_scale, ← sub_eq_zero, ← map_sub, mul_comm (C (A.eval (z^p))) P, ← mul_sub, jet_eval]
  apply sum_eq_zero
  intro k hk
  rw [X_pow_dvd_iff.mp (dvd_mul_of_dvd_right hd P) k
    ((mem_range.mp hk).trans_le hH), mul_zero]

private noncomputable def carry (p : ℕ) : F[X] :=
  ∑ n ∈ Ico 1 p, C (-((p.choose n / p : ℕ):F)) * X^n

private theorem carry_zero (p : ℕ) : (carry p : F[X]).coeff 0 = 0 := by
  simp [carry,finsetSum_coeff]

private theorem carry_log (p : ℕ) [Fact p.Prime] [CharP F p] (n : ℕ) (hn : 1 ≤ n) (hnp : n < p) :
    (carry p : F[X]).coeff n = (-1)^n / n := by
  simp only [carry,finsetSum_coeff,coeff_C_mul_X_pow,sum_ite_eq,ite_eq_left (mem_Ico.mpr ⟨hn,hnp⟩)]
  have h := congrArg (ZMod.castHom (dvd_refl p) F) (sec3_carry_binomial_proof p hn hnp).2
  rw [map_natCast, map_div₀, map_pow, map_neg, map_one, map_natCast] at h
  rw [h, ← neg_div, ← neg_one_mul, ← pow_succ', Nat.sub_add_cancel hn]

private noncomputable def term (p : ℕ) (z y : F) (a j : ℕ) (A : F[X]) : F[X] :=
  (C z * (1+X))^a * (C y + C (z^p) * carry p)^j * A.comp ((C z * (1+X))^p)

private theorem term_sum (p : ℕ) [Fact p.Prime] [CharP F p]
    (b : ℕ → F) (H : ℕ) (hH : H < p) (z y : F) (a j : ℕ) (A : F[X]) :
    jet b H (term p z y a j A) = A.eval (z^p) *
      ∑ i ∈ range (j+1), (z^a * (z^p)^i * y^(j-i) * j.choose i) *
        jet b H ((1+X)^a * carry p ^ i) := by
  rw [term, jet_freeze p b H hH, add_comm (C y), add_pow, Finset.mul_sum,map_sum]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [← jet_scale]
  congr 1
  simp only [mul_pow,map_mul,map_pow,map_natCast]
  ring

/-- Every coefficient in the normalized variable is the corresponding invariant
Hasse derivative multiplied by the same power of the base point. -/
private theorem coeff_scale (P : F[X]) (z : F) (k : ℕ) :
    (P.comp (C z * X)).coeff k = z^k * P.coeff k := by
  induction P using Polynomial.induction_on' with
  | add f g hf hg =>
    rw [add_comp,coeff_add,coeff_add,hf,hg,mul_add]
  | monomial n x =>
    rw [← C_mul_X_pow_eq_monomial, mul_comp, C_comp, pow_comp, X_comp,
      mul_pow, ← mul_assoc, ← C_pow, ← C_mul, coeff_C_mul_X_pow, coeff_C_mul_X_pow]
    split
    · rename_i h; rw [h,mul_comm]
    · rw [mul_zero]

private noncomputable def increment (p : ℕ) (z : F) : F[X] :=
  ∑ n ∈ Ico 1 p, C (-((p.choose n / p : ℕ):F) * z^(p-n)) * X^n

private theorem carry_scale (p : ℕ) (z : F) :
    (increment p z).comp (C z * X) = C (z^p) * carry p := by
  rw [increment,carry,Polynomial.sum_comp,Finset.mul_sum]
  refine sum_congr rfl fun n hn ↦ ?_
  have h := (mem_Ico.mp hn).2.le
  rw [mul_comp, C_comp, pow_comp, X_comp, mul_pow, ← mul_assoc, ← C_pow, ← C_mul,
    mul_assoc, ← pow_add, Nat.sub_add_cancel h, ← mul_assoc, ← C_mul, mul_comm _ (z^p)]

private noncomputable def shifted (p : ℕ) (S : Finset F) (r d : F → ℕ)
    (G : F → ℕ → F[X]) (z y : F) : F[X] :=
  ∑ u ∈ S, ∑ j ∈ range (d u + 1),
    (C z + X)^(r u) * (C y + increment p z)^j * (G u j).comp ((C z+X)^p)

private theorem shifted_sum (p : ℕ) (S : Finset F) (r d : F → ℕ)
    (G : F → ℕ → F[X]) (z y : F) (b : ℕ → F) (H : ℕ) :
    (∑ k ∈ range (H+1), b k * z^k * (shifted p S r d G z y).coeff k) =
      ∑ u ∈ S, ∑ j ∈ range (d u + 1), jet b H (term p z y (r u) j (G u j)) := by
  have norm : (shifted p S r d G z y).comp (C z * X) =
      ∑ u ∈ S, ∑ j ∈ range (d u + 1), term p z y (r u) j (G u j) := by
    simp only [shifted,term,Polynomial.sum_comp,mul_comp,pow_comp,add_comp,C_comp,X_comp,comp_assoc,
      carry_scale,show C z+C z*X = C z*(1+X) by ring]
  rw [← show jet b H ((shifted p S r d G z y).comp (C z*X)) =
      ∑ u ∈ S, ∑ j ∈ range (d u + 1), jet b H (term p z y (r u) j (G u j)) by
      simp only [norm, map_sum], jet_eval]
  exact sum_congr rfl fun k _ ↦ by rw [coeff_scale,mul_assoc]

/-- Universal invariant Hasse extraction in the original increment variable.
The polynomial `G u j` gives the coefficient of the last-slot power `Y^j`,
as a polynomial in the penultimate slot raised to the characteristic.
The extracting scalars are chosen before the polynomial and the evaluation point. -/
theorem thm2_2_extraction_proof {F : Type*} [Field F] [DecidableEq F]
    (p : ℕ) [Fact p.Prime] [CharP F p]
    (S : Finset F) (r d : F → ℕ) (hr : ∀ u ∈ S, u = -(r u:F))
    (hd : ∀ u ∈ S, d u < p) (v : F) (hv : v ∈ S) (H : ℕ) (hH : H < p) :
    (∃ b : ℕ → F, ∀ (G : F → ℕ → Polynomial F) (z y : F),
      let Z := Polynomial.C z + Polynomial.X
      let Y := Polynomial.C y + ∑ n ∈ Finset.Ico 1 p,
        Polynomial.C (-((p.choose n / p : ℕ):F) * z^(p-n)) * Polynomial.X^n
      let shifted := ∑ u ∈ S, ∑ j ∈ Finset.range (d u + 1),
        Z^(r u) * Y^j * (G u j).comp (Z^p)
      z^(r v + p*d v) * (G v (d v)).eval (z^p) =
        ∑ k ∈ Finset.range (H+1), b k * z^k * shifted.coeff k) ↔
      (∑ u ∈ S, (d u + 1)) ≤ H + 1 := by
  change (∃ b : ℕ → F, ∀ (G : F → ℕ → F[X]) (z y : F),
      z^(r v + p*d v) * (G v (d v)).eval (z^p) =
        ∑ k ∈ range (H+1), b k * z^k * (shifted p S r d G z y).coeff k) ↔ _
  rw [← thm2_2_carry_threshold_proof p S r d hr hd v hv H hH
    (carry p) (carry_zero p) (carry_log p)]
  constructor
  · rintro ⟨b, h⟩
    refine ⟨b, ?_⟩
    intro u hu j hj
    let G := fun (w : F) (i : ℕ) ↦ if w = u ∧ i = j then (1:F[X]) else 0
    have he := h G 1 0
    rw [shifted_sum, sum_eq_single_of_mem u hu] at he
    · rw [sum_eq_single_of_mem j (mem_range.mpr (Nat.lt_succ_of_le hj))] at he
      · have gg : (G v (d v)).eval (1^p) = if u = v ∧ j = d v then (1:F) else 0 := by
          simp [G,eq_comm]
          split <;> simp
        rw [gg, one_pow, one_mul] at he
        simpa [term,G,jet_eval] using he.symm
      · intro i _ hij
        simp [term,G,hij]
    · intro w _ hwu
      apply sum_eq_zero
      intro i _
      simp [term,G,hwu]
  · rintro ⟨b,hb⟩
    refine ⟨b,?_⟩
    intro G z y
    have hit (u : F) (hu : u ∈ S) (i : ℕ) (hi : i ≤ d u) :
        jet b H ((1+X)^r u * carry p ^ i) = if u = v ∧ i = d v then 1 else 0 := by
      rw [jet_eval]
      exact hb u hu i hi
    have vanish (u : F) (hu : u ∈ S) (j : ℕ) (hj : j ≤ d u)
        (hne : ¬ (u = v ∧ j = d v)) : jet b H (term p z y (r u) j (G u j)) = 0 := by
      rw [term_sum p b H hH, sum_eq_zero, mul_zero]
      intro i hi
      have hij := Nat.lt_succ_iff.mp (mem_range.mp hi)
      rw [hit u hu i (hij.trans hj), ite_eq_right, mul_zero]
      rintro ⟨rfl,hi⟩
      exact hne ⟨rfl,by omega⟩
    rw [shifted_sum, sum_eq_single_of_mem v hv]
    · rw [sum_eq_single_of_mem (d v) (mem_range.mpr (Nat.lt_succ_self _))]
      · rw [term_sum p b H hH, sum_eq_single_of_mem (d v) (mem_range.mpr (Nat.lt_succ_self _))]
        · rw [hit v hv _ le_rfl, ite_eq_left ⟨rfl,rfl⟩, Nat.sub_self, pow_zero,
            Nat.choose_self, Nat.cast_one, pow_add, pow_mul]
          ring
        · intro i hi hne
          rw [hit v hv i (Nat.lt_succ_iff.mp (mem_range.mp hi)),
            ite_eq_right (fun h ↦ hne h.2),mul_zero]
      · intro j hj hne
        exact vanish v hv j (Nat.lt_succ_iff.mp (mem_range.mp hj)) (fun h ↦ hne h.2)
    · intro u hu hne
      exact sum_eq_zero fun j hj ↦ vanish u hu j (Nat.lt_succ_iff.mp (mem_range.mp hj))
        (fun h ↦ hne h.1)

end SixExp
