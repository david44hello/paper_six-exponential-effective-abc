-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module


public import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

public section

namespace SixExp

/-- The harmonic length already suffices for fourth-moment concentration. -/
theorem harmonic_gain {N : ℕ} (hN : 2 ≤ N) :
    4 / (harmonic (2^(15000*N)-1):ℝ) < (1 / (64 * (N:ℝ))) / 40 := by
  have pos : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have lh := log_add_one_le_harmonic (2^(15000*N)-1)
  rw [Nat.sub_add_cancel (show 1 ≤ 2^(15000*N) from Nat.one_le_pow _ _ (by decide)), Nat.cast_pow,
    Nat.cast_ofNat, Real.log_pow, Nat.cast_mul, Nat.cast_ofNat] at lh
  have hh : 10240 * (N:ℝ) < (harmonic (2^(15000*N)-1):ℝ) := by
    linarith only [lh, mul_lt_mul_of_pos_left Real.log_two_gt_d9 pos, pos]
  have hp : 0 < (harmonic (2^(15000*N)-1):ℝ) := lt_trans (by positivity) hh
  field_simp
  linarith only [hh]

/-- One exponent of slack suffices to pass from a natural tower to a real logarithm. -/
theorem log_step {a b : ℕ} (hab : a < b) :
    ((2^a:ℕ):ℝ) < Real.log ((2^(2^b):ℕ):ℝ) := by
  rw [Nat.cast_pow 2 (2^b), Nat.cast_ofNat, Real.log_pow]
  have h : ((2^a:ℕ):ℝ) * 2 ≤ ((2^b:ℕ):ℝ) := by
    exact_mod_cast (show 2^a * 2 ≤ 2^b by
      rw [← pow_succ]
      exact Nat.pow_le_pow_right (by decide) hab)
  have hp : 0 < ((2^b:ℕ):ℝ) := by positivity
  linarith only [h, mul_lt_mul_of_pos_left Real.log_two_gt_d9 hp, hp]

/-- Bound the channel count and the obstruction parameter simultaneously. -/
theorem channel_growth {B : ℕ} (hB : 64 ≤ B) :
    ((2^(B^5))^20 * B)^3 < 2^(B^6) := by
  have hpow : 0 < B^5 := pow_pos (show 0 < B by omega) 5
  have hb : B ≤ 2^(B^5) := (Nat.le_self_pow (by decide) B).trans Nat.lt_two_pow_self.le
  calc
    _ ≤ ((2^(B^5))^20 * 2^(B^5))^3 := Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hb) _
    _ = 2^(B^5 * 63) := by rw [← pow_succ, ← pow_mul, ← pow_mul]
    _ < 2^(B^6) := Nat.pow_lt_pow_right (by decide) (by
      rw [show B^6 = B^5 * B from pow_succ B 5]
      exact Nat.mul_lt_mul_of_pos_left hB hpow)

/-- Numerical closing step common to both lengths of the tower. -/
theorem finish_tower {B r : ℕ} (hB : 64 ≤ B) (hr : B^6 < r) :
    ((2^(((2^(B^5))^20 * B)^3):ℕ):ℝ) < Real.log ((2^(2^(2^r)):ℕ):ℝ) :=
  log_step ((channel_growth hB).trans (Nat.pow_lt_pow_right (by decide) hr))

private theorem large_scale {N : ℕ} (hN : 2 ≤ N) : 64 ≤ 2^(15000*N) :=
  Nat.pow_le_pow_right (n := 2) (i := 6) (by decide) (by omega)

theorem shift_three {a b : ℕ} (h : a+3 ≤ b) : 6*2^a < 2^b := by
  calc
    _ < 2^a * 2^3 := by rw [Nat.mul_comm 6]; exact Nat.mul_lt_mul_of_pos_left (by decide) (by positivity)
    _ ≤ 2^b := by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) h

theorem bound_six {N s B : ℕ} (hN : 2 ≤ N) (hs : s = 2^(15000*N)) (hB : B = 2^(2^(s^4))) :
    ((2^(((2^(B^5))^20 * B)^3):ℕ):ℝ) <
      Real.log ((2^(2^(2^(2^(2^(2^(65536*N)))))):ℕ):ℝ) := by
  have low : 64 ≤ s := hs.symm ▸ large_scale hN
  have hlarge : s ≤ s^4 := Nat.le_self_pow (by decide) s
  have exp1 : s^4 + 3 ≤ 2^(65536*N) := by
    have hs4 : s^4 = 2^(15000*N*4) := by rw [hs, ← pow_mul]
    have h := shift_three (a := 15000*N*4) (b := 65536*N) (by omega)
    rw [← hs4] at h
    omega
  have exp2 := shift_three exp1
  apply finish_tower (r := 2^(2^(2^(65536*N))))
  · exact low.trans (hlarge.trans (Nat.lt_two_pow_self.le.trans (hB.symm ▸ Nat.lt_two_pow_self.le)))
  · rw [hB, ← pow_mul, Nat.mul_comm _ 6]
    exact Nat.pow_lt_pow_right (by decide) exp2

theorem bound_five {N s B : ℕ} (hN : 2 ≤ N) (hs : s = 2^(15000*N)) (hB : B = 2^(s^14)) :
    ((2^(((2^(B^5))^20 * B)^3):ℕ):ℝ) <
      Real.log ((2^(2^(2^(2^(2^(262144*N))))):ℕ):ℝ) := by
  have low : 64 ≤ s := hs.symm ▸ large_scale hN
  have hlarge : s ≤ s^14 := Nat.le_self_pow (by decide) s
  have exp1 : 6*s^14 < 2^(262144*N) := by
    rw [hs, ← pow_mul]
    exact shift_three (by omega)
  apply finish_tower (r := 2^(2^(262144*N)))
  · exact low.trans (hlarge.trans (hB.symm ▸ Nat.lt_two_pow_self.le))
  · rw [hB, ← pow_mul, Nat.mul_comm _ 6]
    exact Nat.pow_lt_pow_right (by decide) exp1

/-- The contact losses leave more than half the reciprocal-height allowance. -/
theorem contact_loss {N s : ℕ} (hN : 2 ≤ N) (hs : s = 2^(15000*N)) :
    20 / (64*(N:ℝ)) + 3 / (s:ℝ)^6 < 1 / (2*(N:ℝ)) := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hnat : 16*N < s^6 := by
    calc
      _ ≤ 15000*N := by omega
      _ < s := hs.symm ▸ Nat.lt_two_pow_self
      _ ≤ s^6 := Nat.le_self_pow (by decide) s
  have h : 16 * (N:ℝ) < (s:ℝ)^6 := by exact_mod_cast hnat
  have hpos : 0 < (s:ℝ) := by rw [hs]; positivity
  field_simp
  linarith only [h]

/-- Recover the radical alternative from the logarithmic comparison above a given height. -/
theorem height_alternative {n : ℕ} {c r t h : ℝ} (hc : 0 < c) (hr : 0 < r) (ht : 0 < t)
    (hbound : h < Real.log t)
    (compare : h < Real.log c → (1 - 1/((n:ℝ)+2)) * Real.log c ≤ Real.log r) :
    c ≤ max t (r ^ (1 + 1/((n:ℝ)+1))) := by
  rcases le_or_gt c t with hct | htc
  · exact le_max_of_le_left hct
  apply le_max_of_le_right
  apply (Real.log_le_log_iff hc (Real.rpow_pos_of_pos hr _)).mp
  rw [Real.log_rpow hr]
  have hc' := compare (hbound.trans (Real.log_lt_log ht htc))
  calc
    _ = (1 + 1/((n:ℝ)+1)) * ((1 - 1/((n:ℝ)+2)) * Real.log c) := by
      field_simp
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hc' (by positivity)

end SixExp
