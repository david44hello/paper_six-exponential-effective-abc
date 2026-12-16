-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module


public import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.Nat.Factorial.NatCast
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Extracting a highest jet at one node

We use Hasse coefficients, so the binomial form of the confluent Vandermonde
matrix works over any field. Invertible row and column factorials leave the
first separating row count unchanged.
-/

public section

namespace SixExp
open Polynomial
variable {F : Type*} [Field F]

private theorem vanishing_jet (P : F[X]) (u : F) (m : ℕ) :
    (X - C u)^m ∣ P ↔ ∀ j < m, (taylor u P).coeff j = 0 := by
  rw [← X_pow_dvd_iff, ← map_dvd_iff (taylorEquiv u)]
  change taylor u ((X-C u)^m) ∣ taylor u P ↔ _
  simp

private theorem factor_degree (S : Finset F) (m : F → ℕ) :
    (∏ u ∈ S, (X - C u)^(m u)).natDegree = ∑ u ∈ S, m u := by
  rw [natDegree_prod_of_monic _ _ (fun u _ ↦ (monic_X_sub_C u).pow _)]
  simp [natDegree_pow]

private theorem jets_lower (S : Finset F) (m : F → ℕ) {P : F[X]} (hp : P ≠ 0)
    (h : ∀ u ∈ S, ∀ j < m u, (taylor u P).coeff j = 0) :
    ∑ u ∈ S, m u ≤ P.natDegree := by
  rw [← factor_degree]
  apply natDegree_le_of_dvd _ hp
  refine Finset.prod_dvd_of_coprime (fun a _ b _ hab ↦ ?_) (fun u hu ↦ ?_)
  · exact (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero_of_ne hab).isUnit).pow
  · exact (vanishing_jet P u (m u)).mpr (h u hu)

variable [DecidableEq F]

/-- A Hermite selector for the last coefficient at the distinguished node
exists exactly at degree at least the total multiplicity minus one. -/
theorem jet_selector (S : Finset F) (d : F → ℕ) (v : F) (hv : v ∈ S) (H : ℕ) :
    (∃ P : F[X], P.natDegree ≤ H ∧ ∀ u ∈ S, ∀ j ≤ d u,
      (taylor u P).coeff j = if u = v ∧ j = d v then 1 else 0) ↔
      (∑ u ∈ S, (d u + 1)) ≤ H + 1 := by
  let m : F → ℕ := fun u ↦ if u = v then d u else d u + 1
  have count : ∑ u ∈ S, (d u + 1) = (∑ u ∈ S, m u) + 1 := by
    have split (u : F) : d u + 1 = m u + (if u = v then 1 else 0) := by
      simp only [m]; split <;> simp
    simp_rw [split]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq' _ v, ite_eq_left hv]
  constructor
  · rintro ⟨P,hP,jet⟩
    have hp : P ≠ 0 := by
      intro heq
      simpa [heq] using jet v hv (d v) le_rfl
    have hz : ∀ u ∈ S, ∀ j < m u, (taylor u P).coeff j = 0 := by
      intro u hu j hj
      by_cases huv : u = v
      · subst u
        simp only [m, ite_true] at hj
        rw [jet v hv j hj.le, ite_eq_right (fun h ↦ hj.ne h.2)]
      · simp only [m, ite_eq_right huv] at hj
        rw [jet u hu j (by omega), ite_eq_right (fun h ↦ huv h.1)]
    rw [count]
    exact Nat.add_le_add_right ((jets_lower S m hp hz).trans hP) _
  · intro h
    let Q := ∏ u ∈ S, (X - C u)^(m u)
    have qdeg : Q.natDegree = ∑ u ∈ S, m u := factor_degree S m
    have hq : Q ≠ 0 := (monic_prod_of_monic S _ (fun u _ ↦ (monic_X_sub_C u).pow _)).ne_zero
    have hz (u : F) (hu : u ∈ S) : ∀ j < m u, (taylor u Q).coeff j = 0 :=
      (vanishing_jet Q u (m u)).mp (Finset.dvd_prod_of_mem _ hu)
    have top : (taylor v Q).coeff (d v) ≠ 0 := by
      intro heq
      have hf : ∀ u ∈ S, ∀ j < d u + 1, (taylor u Q).coeff j = 0 := by
        intro u hu j hj
        by_cases huv : u = v
        · subst u
          rcases (Nat.lt_succ_iff.mp hj).eq_or_lt with hj | hj
          · exact hj.symm ▸ heq
          · exact hz v hv _ (by simpa [m])
        · exact hz u hu _ (by simpa [m, huv] using hj)
      have imp := jets_lower S (fun u ↦ d u + 1) hq hf
      rw [count, qdeg] at imp
      omega
    refine ⟨C ((taylor v Q).coeff (d v))⁻¹ * Q, ?_, ?_⟩
    · rw [natDegree_C_mul (inv_ne_zero top), qdeg]
      omega
    intro u hu j hj
    rw [taylor_mul, taylor_C, coeff_C_mul]
    split
    · rename_i he
      rw [he.1, he.2, inv_mul_cancel₀ top]
    · rename_i he
      rw [hz u hu j, mul_zero]
      by_cases huv : u = v
      · subst u
        simp only [m, ite_true]
        exact lt_of_le_of_ne hj (fun hj ↦ he ⟨rfl,hj⟩)
      · simp [m, huv, hj]

omit [DecidableEq F] in
private theorem selector_sum (c : ℕ → F) (H : ℕ) (u : F) (j : ℕ) :
    (taylor u (∑ k ∈ Finset.range (H+1), C (c k) * X^k)).coeff j =
      ∑ k ∈ Finset.range (H+1), c k * (u^(k-j) * (k.choose j:F)) := by
  simp only [map_sum, finsetSum_coeff, taylor_mul, taylor_C, taylor_X_pow,
    coeff_C_mul, coeff_X_add_C_pow]

/-- Exact row threshold for extraction by the binomial-scaled confluent matrix. -/
theorem confluent_threshold (S : Finset F) (d : F → ℕ) (v : F) (hv : v ∈ S) (H : ℕ) :
    (∃ c : ℕ → F, ∀ u ∈ S, ∀ j ≤ d u,
      (∑ k ∈ Finset.range (H+1), c k * (u^(k-j) * (k.choose j:F))) =
        if u = v ∧ j = d v then 1 else 0) ↔
      (∑ u ∈ S, (d u + 1)) ≤ H + 1 := by
  rw [← jet_selector S d v hv H]
  constructor
  · rintro ⟨c,hc⟩
    refine ⟨∑ k ∈ Finset.range (H+1), C (c k) * X^k, ?_, ?_⟩
    · apply natDegree_sum_le_of_forall_le
      intro k hk
      apply natDegree_mul_le.trans
      rw [natDegree_C, zero_add, natDegree_X_pow]
      exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    · intro u hu j hj
      rw [selector_sum, hc u hu j hj]
  · rintro ⟨P,hP,jet⟩
    refine ⟨P.coeff, ?_⟩
    intro u hu j hj
    rw [← selector_sum, ← P.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hP), jet u hu j hj]

/-- The unscaled threshold for the entries of the exponential jets at distinct nodes
`u = -ρ`. No factorial at or above the characteristic occurs. -/
theorem thm2_2_matrix_threshold_proof (p : ℕ) [Fact (Nat.Prime p)] [CharP F p]
    (S : Finset F) (d : F → ℕ) (hd : ∀ u ∈ S, d u < p) (v : F) (hv : v ∈ S)
    (H : ℕ) (hH : H < p) :
    (∃ c : ℕ → F, ∀ u ∈ S, ∀ j ≤ d u,
      (∑ k ∈ Finset.range (H+1), c k *
        (if j ≤ k then u^(k-j) / ((k-j).factorial:F) else 0)) =
          if u = v ∧ j = d v then 1 else 0) ↔
      (∑ u ∈ S, (d u + 1)) ≤ H + 1 := by
  have fac {k : ℕ} (hk : k < p) : (k.factorial:F) ≠ 0 :=
    ((IsUnit.natCast_factorial_iff_of_charP p).mpr hk).ne_zero
  have fv := fac (hd v hv)
  have scale (u : F) (hu : u ∈ S) (j : ℕ) (hj : j ≤ d u) (b c : ℕ → F)
      (rel : ∀ k ≤ H, b k * (k.factorial:F) = c k * ((d v).factorial:F)) :
      ((∑ k ∈ Finset.range (H+1), b k * (u^(k-j) * (k.choose j:F))) =
        if u = v ∧ j = d v then 1 else 0) ↔
      ((∑ k ∈ Finset.range (H+1), c k *
        (if j ≤ k then u^(k-j) / ((k-j).factorial:F) else 0)) =
          if u = v ∧ j = d v then 1 else 0) := by
    have fj := fac (hj.trans_lt (hd u hu))
    rw [← mul_left_inj' fj, ← mul_left_inj' fv (a := ∑ k ∈ Finset.range (H+1),
      c k * (if j ≤ k then u^(k-j) / ((k-j).factorial:F) else 0)),
      Finset.sum_mul, Finset.sum_mul]
    have heq : (if u = v ∧ j = d v then (1:F) else 0) * (j.factorial:F) =
        (if u = v ∧ j = d v then 1 else 0) * ((d v).factorial:F) := by
      split
      · rename_i h; rw [h.2]
      · simp
    rw [heq]
    apply iff_of_eq
    congr 1
    apply Finset.sum_congr rfl
    intro k hk
    have hle := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    split
    · rename_i hjk
      have hkj := fac (lt_of_le_of_lt (Nat.sub_le k j) (hle.trans_lt hH))
      have hbin : (k.choose j:F) * j.factorial * (k-j).factorial = k.factorial := by
        rw [← Nat.cast_mul, ← Nat.cast_mul, Nat.choose_mul_factorial_mul_factorial hjk]
      field_simp
      linear_combination (b k * u^(k-j)) * hbin + u^(k-j) * rel k hle
    · rename_i h
      simp [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge h)]
  rw [← confluent_threshold S d v hv H]
  constructor
  · rintro ⟨c,hc⟩
    let b := fun k : ℕ ↦ c k * ((d v).factorial:F) / k.factorial
    refine ⟨b, fun u hu j hj ↦ (scale u hu j hj b c ?_).mpr (hc u hu j hj)⟩
    intro k hk
    exact div_mul_cancel₀ _ (fac (hk.trans_lt hH))
  · rintro ⟨b,hb⟩
    let c := fun k : ℕ ↦ b k * (k.factorial:F) / (d v).factorial
    refine ⟨c, fun u hu j hj ↦ (scale u hu j hj b c ?_).mp (hb u hu j hj)⟩
    intro k _
    exact (div_mul_cancel₀ _ fv).symm

end SixExp
