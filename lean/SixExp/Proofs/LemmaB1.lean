-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SixExp.Defs.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.NatAntidiagonal
public import Mathlib.Algebra.Order.Interval.Finset.SuccPred
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Nat.Prime.Factorial
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

public section
namespace SixExp

/-!
# Lemma B.1 (Appendix B)

The partial-fraction identity, the low-index identity, the count of nonzero `c_j`, and the pair
count of Lemma B.1.
-/

open Finset Polynomial

/-! ## The partial-fraction identity -/

/-- Pascal step: `S_{n+1}(x) = S_n(x) - S_n(x - 1)` (no hypotheses needed). -/
theorem lemB1_pf_step {F : Type*} [Field F] (n : ℕ) (x : F) :
    ∑ r ∈ range (n + 1 + 1), (-1 : F) ^ r * ((n + 1).choose r : F) / (x - r) =
      ∑ r ∈ range (n + 1), (-1 : F) ^ r * (n.choose r : F) / (x - r) -
        ∑ r ∈ range (n + 1), (-1 : F) ^ r * (n.choose r : F) / (x - 1 - r) := by
  rw [sum_range_succ' _ (n + 1)]
  have e1 : ∀ r ∈ range (n + 1),
      (-1 : F) ^ (r + 1) * (((n + 1).choose (r + 1) : ℕ) : F) / (x - ((r + 1 : ℕ) : F)) =
        (-1 : F) ^ (r + 1) * ((n.choose (r + 1) : ℕ) : F) / (x - ((r + 1 : ℕ) : F)) -
          (-1 : F) ^ r * (n.choose r : F) / (x - 1 - r) := by
    intro r _
    rw [Nat.choose_succ_succ', Nat.cast_add]
    rw [show x - ((r + 1 : ℕ) : F) = x - 1 - r by push_cast; ring]
    ring
  rw [sum_congr rfl e1, sum_sub_distrib]
  have e2 : ∑ r ∈ range (n + 1), (-1 : F) ^ r * (n.choose r : F) / (x - r) =
      ∑ r ∈ range (n + 1),
          (-1 : F) ^ (r + 1) * ((n.choose (r + 1) : ℕ) : F) / (x - ((r + 1 : ℕ) : F)) +
        (-1 : F) ^ 0 * ((n + 1).choose 0 : F) / (x - ((0 : ℕ) : F)) := by
    rw [sum_range_succ (fun r ↦ (-1 : F) ^ (r + 1) * ((n.choose (r + 1) : ℕ) : F) /
      (x - ((r + 1 : ℕ) : F))), Nat.choose_succ_self, sum_range_succ']
    simp
  rw [e2]
  ring

theorem lemB1_partial_fraction_proved {F : Type*} [Field F] (ρ : ℕ) (x : F)
    (hx : ∀ r ≤ ρ, x - r ≠ 0) :
    ∑ r ∈ range (ρ + 1), (-1 : F) ^ r * (ρ.choose r : F) / (x - r) =
      (-1) ^ ρ * (ρ.factorial : F) / ∏ r ∈ range (ρ + 1), (x - r) := by
  induction ρ generalizing x with
  | zero => simp
  | succ n ih =>
    have h1 := ih x (fun r hr ↦ hx r (by omega))
    have h2 := ih (x - 1) (fun r hr ↦ by
      have := hx (r + 1) (by omega)
      push_cast at this
      rwa [sub_sub, add_comm])
    rw [lemB1_pf_step, h1, h2]
    have hA : ∏ r ∈ range (n + 1), (x - r) ≠ 0 :=
      prod_ne_zero_iff.2 fun r hr ↦ hx r (by simp at hr; omega)
    have hB : ∏ r ∈ range (n + 1), (x - 1 - r) ≠ 0 :=
      prod_ne_zero_iff.2 fun r hr ↦ by
        have := hx (r + 1) (by simp at hr; omega)
        push_cast at this
        rwa [sub_sub, add_comm]
    have hP : ∏ r ∈ range (n + 1 + 1), (x - r) ≠ 0 :=
      prod_ne_zero_iff.2 fun r hr ↦ hx r (by simp at hr; omega)
    have eA : ∏ r ∈ range (n + 1 + 1), (x - r) =
        (∏ r ∈ range (n + 1), (x - r)) * (x - ((n + 1 : ℕ) : F)) := prod_range_succ _ _
    have eB : ∏ r ∈ range (n + 1 + 1), (x - r) = (∏ r ∈ range (n + 1), (x - 1 - r)) * x := by
      rw [prod_range_succ']
      congr 1
      · exact prod_congr rfl fun r _ ↦ by push_cast; ring
      · simp
    rw [div_sub_div _ _ hA hB, div_eq_div_iff (mul_ne_zero hA hB) hP]
    rw [Nat.factorial_succ]
    push_cast at eA ⊢
    linear_combination ((-1 : F) ^ n * (n.factorial : F) * ∏ r ∈ range (n + 1), (x - 1 - r)) * eA -
      ((-1 : F) ^ n * (n.factorial : F) * ∏ r ∈ range (n + 1), (x - r)) * eB

/-! ## The low-index identity -/

/-- Pascal step for the truncated sums `L(ρ, j) = ∑_{r<j} (-1)^r C(ρ,r)/(j-r)`:
`L(ρ+1, k+1) = L(ρ, k+1) - L(ρ, k)`. -/
theorem lemB1_low_step {F : Type*} [Field F] (ρ k : ℕ) :
    ∑ r ∈ range (k + 1), (-1 : F) ^ r * ((ρ + 1).choose r : F) / (((k + 1 : ℕ) : F) - r) =
      ∑ r ∈ range (k + 1), (-1 : F) ^ r * (ρ.choose r : F) / (((k + 1 : ℕ) : F) - r) -
        ∑ r ∈ range k, (-1 : F) ^ r * (ρ.choose r : F) / ((k : F) - r) := by
  rw [sum_range_succ', sum_range_succ' (fun r ↦ (-1 : F) ^ r * (ρ.choose r : F) /
    (((k + 1 : ℕ) : F) - r))]
  have e : ∀ r ∈ range k,
      (-1 : F) ^ (r + 1) * (((ρ + 1).choose (r + 1) : ℕ) : F) /
          (((k + 1 : ℕ) : F) - ((r + 1 : ℕ) : F)) =
        (-1 : F) ^ (r + 1) * ((ρ.choose (r + 1) : ℕ) : F) /
            (((k + 1 : ℕ) : F) - ((r + 1 : ℕ) : F)) -
          (-1 : F) ^ r * (ρ.choose r : F) / ((k : F) - r) := by
    intro r _
    rw [Nat.choose_succ_succ', Nat.cast_add]
    rw [show ((k + 1 : ℕ) : F) - ((r + 1 : ℕ) : F) = (k : F) - r by push_cast; ring]
    ring
  rw [sum_congr rfl e, sum_sub_distrib]
  simp only [Nat.choose_zero_right, pow_zero]
  ring

/-- `∑_{r<ρ+1} (-1)^r C(ρ,r)/(ρ+1-r) = (-1)^ρ/(ρ+1)`. -/
theorem lemB1_low_top {F : Type*} [Field F] (ρ : ℕ)
    (hF : ∀ r : ℕ, 1 ≤ r → r ≤ ρ + 1 → (r : F) ≠ 0) :
    ∑ r ∈ range (ρ + 1), (-1 : F) ^ r * (ρ.choose r : F) / (((ρ + 1 : ℕ) : F) - r) =
      (-1) ^ ρ / ((ρ + 1 : ℕ) : F) := by
  have hρ1 : ((ρ + 1 : ℕ) : F) ≠ 0 := hF (ρ + 1) (by omega) le_rfl
  have e : ∀ r ∈ range (ρ + 1), (-1 : F) ^ r * (ρ.choose r : F) / (((ρ + 1 : ℕ) : F) - r) =
      (-1 : F) ^ r * ((ρ + 1).choose r : F) / ((ρ + 1 : ℕ) : F) := by
    intro r hr
    simp only [mem_range] at hr
    have hden : ((ρ + 1 : ℕ) : F) - r ≠ 0 := by
      rw [← Nat.cast_sub (by omega)]
      exact hF _ (by omega) (by omega)
    rw [div_eq_div_iff hden hρ1]
    have h := Nat.choose_mul_succ_eq ρ r
    have h' : (ρ.choose r : F) * ((ρ + 1 : ℕ) : F) =
        ((ρ + 1).choose r : F) * (((ρ + 1 : ℕ) : F) - r) := by
      rw [← Nat.cast_sub (by omega), ← Nat.cast_mul, ← Nat.cast_mul, h]
    linear_combination (-1 : F) ^ r * h'
  rw [sum_congr rfl e, ← sum_div]
  congr 1
  have h := add_pow (-1 : F) 1 (ρ + 1)
  rw [neg_add_cancel, zero_pow (by omega), sum_range_succ] at h
  simp only [one_pow, mul_one, Nat.choose_self, Nat.cast_one] at h
  linear_combination -h

/-- The low-index identity in the form `(-1)^{j+1} C(ρ,j) (H_ρ - H_{ρ-j})`, for `j ≤ ρ`. -/
theorem lemB1_low_aux {F : Type*} [Field F] (ρ : ℕ)
    (hF : ∀ r : ℕ, 1 ≤ r → r ≤ ρ → (r : F) ≠ 0) (j : ℕ) (hj : j ≤ ρ) :
    ∑ r ∈ range j, (-1 : F) ^ r * (ρ.choose r : F) / ((j : F) - r) =
      (-1) ^ (j + 1) * (ρ.choose j : F) *
        (∑ r ∈ Ioc 0 ρ, 1 / (r : F) - ∑ r ∈ Ioc 0 (ρ - j), 1 / (r : F)) := by
  induction ρ generalizing j with
  | zero =>
    obtain rfl : j = 0 := by omega
    simp
  | succ ρ ih =>
    have hF' : ∀ r : ℕ, 1 ≤ r → r ≤ ρ → (r : F) ≠ 0 := fun r h1 h2 ↦ hF r h1 (by omega)
    rcases j with _ | k
    · simp
    · rw [lemB1_low_step]
      by_cases hk : k + 1 ≤ ρ
      · rw [ih hF' (k + 1) hk, ih hF' k (by omega)]
        obtain ⟨m, rfl⟩ : ∃ m, ρ = k + 1 + m := ⟨ρ - (k + 1), by omega⟩
        have e1 : k + 1 + m + 1 - (k + 1) = m + 1 := by omega
        have e2 : k + 1 + m - (k + 1) = m := by omega
        have e3 : k + 1 + m - k = m + 1 := by omega
        rw [e1, e2, e3, sum_Ioc_succ_top (by omega : 0 ≤ k + 1 + m),
          sum_Ioc_succ_top (by omega : 0 ≤ m)]
        have hρ1 : ((k + 1 + m + 1 : ℕ) : F) ≠ 0 := hF _ (by omega) le_rfl
        have hm1 : ((m + 1 : ℕ) : F) ≠ 0 := hF _ (by omega) (by omega)
        have hc := Nat.choose_mul_succ_eq (k + 1 + m) (k + 1)
        rw [show k + 1 + m + 1 - (k + 1) = m + 1 by omega] at hc
        have hc' : ((k + 1 + m).choose (k + 1) : F) * ((k + 1 + m + 1 : ℕ) : F) =
            ((k + 1 + m + 1).choose (k + 1) : F) * ((m + 1 : ℕ) : F) := by
          have := congrArg (Nat.cast : ℕ → F) hc
          push_cast at this ⊢
          exact this
        have hp : ((k + 1 + m + 1).choose (k + 1) : F) =
            ((k + 1 + m).choose k : F) + ((k + 1 + m).choose (k + 1) : F) := by
          rw [Nat.choose_succ_succ']; push_cast; ring
        rw [hp] at hc' ⊢
        have hu : ((m + 1 : ℕ) : F)⁻¹ * ((m + 1 : ℕ) : F) = 1 := inv_mul_cancel₀ hm1
        have hv : ((k + 1 + m + 1 : ℕ) : F)⁻¹ * ((k + 1 + m + 1 : ℕ) : F) = 1 :=
          inv_mul_cancel₀ hρ1
        linear_combination (-1 : F) ^ k *
          (((m + 1 : ℕ) : F)⁻¹ * ((k + 1 + m + 1 : ℕ) : F)⁻¹ * hc' -
            ((k + 1 + m).choose (k + 1) : F) * ((m + 1 : ℕ) : F)⁻¹ * hv +
            (((k + 1 + m).choose k : F) + ((k + 1 + m).choose (k + 1) : F)) *
              ((k + 1 + m + 1 : ℕ) : F)⁻¹ * hu)
      · obtain rfl : ρ = k := by omega
        rw [lemB1_low_top ρ hF, ih hF' ρ le_rfl]
        simp only [Nat.sub_self, Nat.choose_self, Nat.cast_one, Ioc_self, sum_empty]
        rw [sum_Ioc_succ_top (by omega : 0 ≤ ρ)]
        ring

theorem lemB1_low_identity_proved {F : Type*} [Field F] {ρ j : ℕ} (hj : 1 ≤ j) (hjρ : j ≤ ρ)
    (hF : ∀ r : ℕ, 1 ≤ r → r ≤ ρ → (r : F) ≠ 0) :
    ∑ r ∈ range j, (-1 : F) ^ r * (ρ.choose r : F) / ((j : F) - r) =
      (-1) ^ (j + 1) * (ρ.choose j : F) * ∑ r ∈ Icc (ρ - j + 1) ρ, 1 / (r : F) := by
  rw [lemB1_low_aux ρ hF j hjρ, Icc_add_one_left_eq_Ioc,
    ← sum_Ioc_consecutive _ (Nat.zero_le (ρ - j)) (Nat.sub_le ρ j)]
  ring

/-! ## The coefficients `c_j` -/

/-- `[x^r] (1 - x)^ρ = (-1)^r C(ρ, r)`. -/
theorem lemB1_coeff_one_sub_X_pow {R : Type*} [CommRing R] (ρ r : ℕ) :
    (((1 : R[X]) - X) ^ ρ).coeff r = (-1 : R) ^ r * (ρ.choose r : R) := by
  have e : ((1 : R[X]) - X) ^ ρ = C ((-1 : R) ^ ρ) * (X + C (-1)) ^ ρ := by
    rw [C_pow, ← mul_pow]
    congr 1
    simp only [map_neg, map_one]
    ring
  rw [e, coeff_C_mul, coeff_X_add_C_pow]
  rcases le_or_gt r ρ with h | h
  · obtain ⟨t, rfl⟩ : ∃ t, ρ = r + t := ⟨ρ - r, by omega⟩
    rw [Nat.add_sub_cancel_left, pow_add]
    have h1 : (-1 : R) ^ t * (-1) ^ t = 1 := by
      rw [← pow_add]
      exact Even.neg_one_pow ⟨t, rfl⟩
    linear_combination ((-1 : R) ^ r * ((r + t).choose r : R)) * h1
  · rw [Nat.choose_eq_zero_of_lt h]
    simp

/-- For `j < p`: `c_j = ∑_{r<j} (-1)^r C(ρ,r)/(j - r)` in `𝔽_p`. -/
theorem lemB1Coeff_eq (p ρ j : ℕ) [Fact p.Prime] (hj : j < p) :
    lemB1Coeff p ρ j =
      ∑ r ∈ range j, (-1 : ZMod p) ^ r * (ρ.choose r : ZMod p) / ((j : ZMod p) - r) := by
  have hS : ∀ m, (∑ d ∈ Ico 1 p, C ((d : ZMod p)⁻¹) * (X : (ZMod p)[X]) ^ d).coeff m =
      if m ∈ Ico 1 p then ((m : ZMod p))⁻¹ else 0 := by
    intro m
    rw [finsetSum_coeff]
    simp only [coeff_C_mul_X_pow]
    exact sum_ite_eq (Ico 1 p) m (fun d ↦ ((d : ZMod p))⁻¹)
  unfold lemB1Coeff
  rw [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ]
  simp only [hS, lemB1_coeff_one_sub_X_pow]
  rw [ite_eq_right (show ¬ (j - j ∈ Ico 1 p) by simp), mul_zero, add_zero]
  refine sum_congr rfl fun r hr ↦ ?_
  simp only [mem_range] at hr
  rw [ite_eq_left (show j - r ∈ Ico 1 p by simp only [mem_Ico]; omega), Nat.cast_sub hr.le,
    div_eq_mul_inv]

theorem lemB1_natCast_ne_zero (p : ℕ) [Fact p.Prime] {n : ℕ} (h1 : 1 ≤ n) (h2 : n < p) :
    (n : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  intro h
  exact absurd (Nat.le_of_dvd (by omega) h) (by omega)

theorem lemB1_choose_ne_zero (p : ℕ) [Fact p.Prime] {ρ k : ℕ} (hρ : ρ < p) (hk : k ≤ ρ) :
    (ρ.choose k : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  intro h
  have h2 : p ∣ ρ.factorial := h.trans ⟨k.factorial * (ρ - k).factorial, by
    rw [← mul_assoc]; exact (Nat.choose_mul_factorial_mul_factorial hk).symm⟩
  rw [(Fact.out : p.Prime).dvd_factorial] at h2
  omega

/-- For `ρ < j < p`, `c_j ≠ 0`. -/
theorem lemB1_coeff_high (p : ℕ) [Fact p.Prime] {ρ j : ℕ} (hρj : ρ < j) (hj : j < p) :
    lemB1Coeff p ρ j ≠ 0 := by
  have hp := (Fact.out : p.Prime)
  have hsub :
      ∑ r ∈ range (ρ + 1), (-1 : ZMod p) ^ r * (ρ.choose r : ZMod p) / ((j : ZMod p) - r) =
        ∑ r ∈ range j, (-1 : ZMod p) ^ r * (ρ.choose r : ZMod p) / ((j : ZMod p) - r) := by
    refine sum_subset (fun r hr ↦ by simp only [mem_range] at hr ⊢; omega) fun r _ hr ↦ ?_
    simp only [mem_range, not_lt] at hr
    rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp
  have hx : ∀ r ≤ ρ, (j : ZMod p) - r ≠ 0 := fun r hr ↦ by
    rw [← Nat.cast_sub (by omega)]
    exact lemB1_natCast_ne_zero p (by omega) (by omega)
  rw [lemB1Coeff_eq p ρ j hj, ← hsub, lemB1_partial_fraction_proved ρ _ hx]
  refine div_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) ?_)
    (prod_ne_zero_iff.2 fun r hr ↦ hx r (by simp only [mem_range] at hr; omega))
  rw [Ne, ZMod.natCast_eq_zero_iff, hp.dvd_factorial]
  omega

theorem lemB1_coeff_one (p : ℕ) [Fact p.Prime] (ρ : ℕ) : lemB1Coeff p ρ 1 = 1 := by
  rw [lemB1Coeff_eq p ρ 1 (Fact.out : p.Prime).one_lt]
  simp

/-- A zero `c_j` (`1 ≤ j ≤ p-1`) has `j ≥ 2` and `c_{j-1} ≠ 0`. -/
theorem lemB1_zero_prev (p : ℕ) [Fact p.Prime] {ρ j : ℕ} (hρ : ρ < p) (hj1 : 1 ≤ j)
    (hjp : j ≤ p - 1) (hz : lemB1Coeff p ρ j = 0) :
    2 ≤ j ∧ lemB1Coeff p ρ (j - 1) ≠ 0 := by
  have hjρ : j ≤ ρ := by
    by_contra h
    exact lemB1_coeff_high p (by omega) (by omega) hz
  have hj2 : j ≠ 1 := by
    rintro rfl
    rw [lemB1_coeff_one] at hz
    exact one_ne_zero hz
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 2 := ⟨j - 2, by omega⟩
  refine ⟨by omega, ?_⟩
  rw [show i + 2 - 1 = i + 1 by omega]
  have hF : ∀ r : ℕ, 1 ≤ r → r ≤ ρ → (r : ZMod p) ≠ 0 :=
    fun r h1 h2 ↦ lemB1_natCast_ne_zero p h1 (by omega)
  have c2 := (lemB1Coeff_eq p ρ (i + 2) (by omega)).trans
    (lemB1_low_identity_proved (F := ZMod p) (j := i + 2) (by omega) hjρ hF)
  have c1 := (lemB1Coeff_eq p ρ (i + 1) (by omega)).trans
    (lemB1_low_identity_proved (F := ZMod p) (j := i + 1) (by omega) (by omega) hF)
  have hT : ∑ r ∈ Icc (ρ - (i + 2) + 1) ρ, 1 / (r : ZMod p) =
      1 / ((ρ - (i + 1) : ℕ) : ZMod p) + ∑ r ∈ Icc (ρ - (i + 1) + 1) ρ, 1 / (r : ZMod p) := by
    rw [show ρ - (i + 2) + 1 = ρ - (i + 1) by omega,
      Icc_eq_cons_Ioc (by omega : ρ - (i + 1) ≤ ρ), sum_cons, Icc_add_one_left_eq_Ioc]
  have ha : ((ρ - (i + 1) : ℕ) : ZMod p) ≠ 0 := lemB1_natCast_ne_zero p (by omega) (by omega)
  have hsign : ∀ n : ℕ, (-1 : ZMod p) ^ n ≠ 0 := fun n ↦ pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)
  rw [c2, hT] at hz
  rw [c1]
  rcases mul_eq_zero.1 hz with h | h
  · exact absurd h (mul_ne_zero (hsign _) (lemB1_choose_ne_zero p hρ hjρ))
  · have hT1 : ∑ r ∈ Icc (ρ - (i + 1) + 1) ρ, 1 / (r : ZMod p) =
        -(1 / ((ρ - (i + 1) : ℕ) : ZMod p)) := by
      linear_combination h
    rw [hT1]
    exact mul_ne_zero (mul_ne_zero (hsign _) (lemB1_choose_ne_zero p hρ (by omega)))
      (neg_ne_zero.2 (one_div_ne_zero ha))

theorem lemB1_count_proved (p : ℕ) [Fact p.Prime] {ρ : ℕ} (hρ : ρ < p) :
    p - 1 ≤ 2 * ((Icc 1 (p - 1)).filter fun j ↦ lemB1Coeff p ρ j ≠ 0).card := by
  have hsum := card_filter_add_card_filter_not (s := Icc 1 (p - 1))
    (fun j ↦ lemB1Coeff p ρ j ≠ 0)
  rw [Nat.card_Icc] at hsum
  have hinj : ((Icc 1 (p - 1)).filter fun j ↦ ¬ lemB1Coeff p ρ j ≠ 0).card ≤
      ((Icc 1 (p - 1)).filter fun j ↦ lemB1Coeff p ρ j ≠ 0).card := by
    refine card_le_card_of_injOn (fun j ↦ j - 1) ?_ ?_
    · intro j hj
      simp only [coe_filter, mem_Icc, not_not, Set.mem_ofPred_eq] at hj ⊢
      obtain ⟨h2, hne⟩ := lemB1_zero_prev p hρ hj.1.1 hj.1.2 hj.2
      exact ⟨⟨by omega, by omega⟩, hne⟩
    · intro a ha b hb hab
      simp only [coe_filter, mem_Icc, Set.mem_ofPred_eq] at ha hb hab
      omega
  omega

theorem lemB1_pairs_proved (p : ℕ) [Fact p.Prime] {ρ B : ℕ} (hρ : ρ < p) (hB : 2 ≤ B)
    (hBp : B < p) :
    B * (p - 1) ≤ 4 * ((Icc 1 B ×ˢ Icc 1 (p - 1)).filter fun aj : ℕ × ℕ ↦
      lemB1Coeff p ρ aj.2 - (aj.1 : ZMod p) * lemB1Coeff p ρ (p + aj.2) ≠ 0).card := by
  have hcount := lemB1_count_proved p hρ
  have hper : ∀ j, lemB1Coeff p ρ j ≠ 0 → B - 1 ≤ ((Icc 1 B).filter fun a : ℕ ↦
      lemB1Coeff p ρ j - (a : ZMod p) * lemB1Coeff p ρ (p + j) ≠ 0).card := by
    intro j hj
    have h1 : ((Icc 1 B).filter fun a : ℕ ↦
        ¬ (lemB1Coeff p ρ j - (a : ZMod p) * lemB1Coeff p ρ (p + j) ≠ 0)).card ≤ 1 := by
      rw [card_le_one]
      intro a ha b hb
      simp only [mem_filter, mem_Icc, not_not, sub_eq_zero] at ha hb
      have hc : lemB1Coeff p ρ (p + j) ≠ 0 := by
        intro h
        rw [h, mul_zero] at ha
        exact hj ha.2
      have hab : (a : ZMod p) = b := mul_right_cancel₀ hc (ha.2.symm.trans hb.2)
      rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)] at hab
      exact hab
    have h2 := card_filter_add_card_filter_not (s := Icc 1 B) (fun a : ℕ ↦
      lemB1Coeff p ρ j - (a : ZMod p) * lemB1Coeff p ρ (p + j) ≠ 0)
    rw [Nat.card_Icc] at h2
    omega
  have hmain : (B - 1) * ((Icc 1 (p - 1)).filter fun j ↦ lemB1Coeff p ρ j ≠ 0).card ≤
      ((Icc 1 B ×ˢ Icc 1 (p - 1)).filter fun aj : ℕ × ℕ ↦
        lemB1Coeff p ρ aj.2 - (aj.1 : ZMod p) * lemB1Coeff p ρ (p + aj.2) ≠ 0).card := by
    calc (B - 1) * ((Icc 1 (p - 1)).filter fun j ↦ lemB1Coeff p ρ j ≠ 0).card
        = ∑ j ∈ Icc 1 (p - 1), (B - 1) * (if lemB1Coeff p ρ j ≠ 0 then 1 else 0) := by
          rw [card_filter, mul_sum]
      _ ≤ ∑ j ∈ Icc 1 (p - 1), ((Icc 1 B).filter fun a : ℕ ↦
            lemB1Coeff p ρ j - (a : ZMod p) * lemB1Coeff p ρ (p + j) ≠ 0).card := by
          refine sum_le_sum fun j _ ↦ ?_
          split_ifs with h
          · rw [mul_one]
            exact hper j h
          · simp
      _ = _ := by
          rw [card_filter, sum_product, sum_comm]
          refine sum_congr rfl fun j _ ↦ ?_
          rw [card_filter]
  obtain ⟨b, rfl⟩ : ∃ b, B = b + 2 := ⟨B - 2, by omega⟩
  rw [show b + 2 - 1 = b + 1 by omega] at hmain
  have h3 := Nat.mul_le_mul_left (b + 2) hcount
  nlinarith

end SixExp
