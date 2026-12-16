-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module


public import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

public section

namespace SixExp

private theorem scale_gap {t s : ℕ} (ht : 10 ≤ t) (hs : s = 2^t) :
    4 + 7*t < s := by
  have h := Nat.mul_lt_mul_of_pos_right (Nat.lt_two_pow_self (n := t-4))
    (show 0 < 2^4 by decide)
  rw [← pow_add, Nat.sub_add_cancel (by omega), ← hs] at h
  omega

/-- A common majorant for the determinant and restricted-window estimates. -/
theorem multiplier_growth {t s w : ℕ} (ht : 10 ≤ t) (hs : s = 2^t) (hw : 1 ≤ w) :
    2*s*((4*s^6)^w + 2) < 2^(s*w) := by
  have gap := scale_gap ht hs
  have hs1 : 1 ≤ s := by omega
  have hu : 2 ≤ (4*s^6)^w := by
    have : 1 ≤ s^6 := Nat.one_le_pow _ _ hs1
    exact le_trans (by omega : 2 ≤ 4*s^6) (Nat.le_self_pow (by omega) _)
  calc
    _ ≤ (4*s)*(4*s^6)^w := by
      have h := Nat.mul_le_mul_left (2*s) hu
      linarith only [h]
    _ ≤ (4*s)^w*(4*s^6)^w := Nat.mul_le_mul_right _ (Nat.le_self_pow (by omega) _)
    _ = 2^((4+7*t)*w) := by
      rw [← mul_pow, pow_mul]
      congr 1
      rw [hs, pow_add, Nat.mul_comm 7, pow_mul]
      ring
    _ < _ := Nat.pow_lt_pow_right (by decide) (Nat.mul_lt_mul_of_pos_right gap hw)

/-- The full determinant recursion fits the double-exponential budget. -/
theorem determinant_growth {N s : ℕ} (hN : 2 ≤ N) (hs : s = 2^(15000*N)) :
    2*s*((4*s^6)^(2^(2*s)) + 2) < 2^(2^(s^2)) := by
  have gap := scale_gap (by omega) hs
  refine (multiplier_growth (by omega) hs (Nat.one_le_pow _ _ (by decide))).trans ?_
  apply Nat.pow_lt_pow_right (by decide)
  calc
    _ ≤ 2^s * 2^(2*s) := Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
    _ < _ := by
      rw [← pow_add]
      apply Nat.pow_lt_pow_right (by decide)
      nlinarith

/-- Both normalized degrees at the exceptional-slot cutoff, including the multiplier. -/
theorem window_growth {N s g : ℕ} (hN : 2 ≤ N) (hs : s = 2^(15000*N))
    (hg : g ≤ 2 * Nat.log 2 s) :
    (4*s^6)^(2^g) < 2^(s^3) ∧ 2*(s-1)*((4*s^6)^(2^g)+1) < 2^(s^3) := by
  have gap := scale_gap (by omega) hs
  have hw : 2^g ≤ s^2 := by
    rw [hs, ← pow_mul, Nat.mul_comm _ 2]
    exact Nat.pow_le_pow_right (by decide) (by rw [hs, Nat.log_pow (by decide)] at hg; exact hg)
  have major : 2*s*((4*s^6)^(2^g)+2) < 2^(s^3) := by
    refine (multiplier_growth (by omega) hs (Nat.one_le_pow _ _ (by decide))).trans_le ?_
    apply Nat.pow_le_pow_right (by decide)
    convert Nat.mul_le_mul_left s hw using 1
    ring
  constructor
  · apply lt_of_le_of_lt _ major
    exact le_trans (Nat.le_add_right _ _) (Nat.le_mul_of_pos_left _ (by omega))
  · apply lt_of_le_of_lt _ major
    gcongr <;> omega

set_option exponentiation.threshold 1024 in
/-- Dominance of the threshold power in the comparison argument, for either degree budget. -/
theorem threshold_growth {N s : ℕ} (hN : 2 ≤ N) (hs : s = 2^(15000*N)) :
    ((2^(2^(s^2)))^(s^10))^1000 < 2^(2^(s^4)) ∧
    ((2^(s^3))^(s^10))^1000 < 2^(s^14) := by
  have gap := scale_gap (by omega) hs
  have hbig : 1000 < s := by omega
  constructor
  · rw [← pow_mul, ← pow_mul, ← Nat.mul_assoc]
    apply Nat.pow_lt_pow_right (by decide)
    calc
      _ ≤ 2^(s^2) * (2^s)^10 * 2^10 := by
        have hs2 : s ≤ 2^s := Nat.lt_two_pow_self.le
        gcongr
        decide
      _ < _ := by
        rw [← pow_mul, ← pow_add, ← pow_add]
        apply Nat.pow_lt_pow_right (by decide)
        nlinarith [show 2*s^2 ≤ s^4 by
          calc
            _ ≤ s^2 * s^2 := Nat.mul_le_mul_right _ (by nlinarith)
            _ = _ := by ring]
  · rw [← pow_mul, ← pow_mul, ← Nat.mul_assoc]
    apply Nat.pow_lt_pow_right (by decide)
    calc
      _ < s^3 * s^10 * s := Nat.mul_lt_mul_of_pos_left hbig (by positivity)
      _ = _ := by ring

/-- Both choices of degree budget dominate the same single exponential. -/
theorem lower_budget {s : ℕ} (hs : 1000 < s) :
    2^(12*s) ≤ 2^(2^(s^2)) ∧ 2^(12*s) ≤ 2^(s^3) := by
  have h : 12*s ≤ s^2 := by nlinarith
  constructor
  · exact Nat.pow_le_pow_right (by decide) (h.trans Nat.lt_two_pow_self.le)
  · exact Nat.pow_le_pow_right (by decide)
      (h.trans (Nat.pow_le_pow_right (by omega) (by decide)))

/-- Remaining elementary size comparisons for either degree budget. -/
theorem scale_checks {s E L : ℕ} (hs : 1000 < s) (he : E ≤ s) (hl : 2^(12*s) ≤ L) :
    E*(2*E+s)*(4*s+1) < s^6 ∧ 12*E^2*s^6 < L ∧ 8*E < L^8 ∧
      3*s^3*2^s < L ∧ 4*s^2 < L ∧ s^3 < L ∧ 2^(6*E)*s < L := by
  have hs2 : s ≤ 2^s := Nat.lt_two_pow_self.le
  have hsmall : 12 ≤ 2^s := by omega
  have major : 12*s^2*s^6 < L := by
    apply lt_of_lt_of_le _ hl
    calc
      _ ≤ 2^s*(2^s)^2*(2^s)^6 := by gcongr
      _ < _ := by
        rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
        exact Nat.pow_lt_pow_right (by decide) (by omega)
  have h3 : 3*s^3*2^s < L := by
    apply lt_of_lt_of_le _ hl
    have : 3 ≤ 2^s := by omega
    calc
      _ ≤ 2^s*(2^s)^3*2^s := by gcongr
      _ < _ := by
        rw [← pow_mul, ← pow_add, ← pow_add]
        exact Nat.pow_lt_pow_right (by decide) (by omega)
  have hs3 : 8*s^3 < L := by
    apply lt_of_le_of_lt _ h3
    have := Nat.mul_le_mul_left (s^3) hsmall
    linarith only [this, Nat.zero_le (s^3)]
  have hsq : s ≤ s^2 := Nat.le_self_pow (by decide) _
  have hc : s^2 ≤ s^3 := Nat.pow_le_pow_right (by omega) (by decide)
  refine ⟨?_, lt_of_le_of_lt ?_ major, ?_, h3, by omega, by omega, ?_⟩
  · calc
      _ ≤ s*(2*s+s)*(4*s+s) := by gcongr; omega
      _ = 15 * s^3 := by ring
      _ < s^3 * s^3 := Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
      _ = _ := by ring
  · gcongr
  · exact lt_of_lt_of_le (by omega : 8*E < L) (Nat.le_self_pow (by decide) _)
  · apply lt_of_lt_of_le _ hl
    calc
      _ ≤ 2^(6*s)*2^s := by gcongr
      _ < _ := by rw [← pow_add]; exact Nat.pow_lt_pow_right (by decide) (by omega)

set_option exponentiation.threshold 1024 in
theorem interpolation_growth {B L s : ℕ} (hs : 1000 < s)
    (hb : (L^(s^10))^1000 < B) : L^1000 < 2^(B^5) := by
  have h : L ≤ L^(s^10) := Nat.le_self_pow (by positivity) _
  exact ((lt_of_le_of_lt (Nat.pow_le_pow_left h 1000) hb).trans_le
    (Nat.le_self_pow (by decide) B)).trans Nat.lt_two_pow_self

end SixExp
