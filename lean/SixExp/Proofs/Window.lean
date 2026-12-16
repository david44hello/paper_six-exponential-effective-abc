-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module


public import SixExp.Defs.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Degree, energy and the surplus of forbidden positions

We keep the slot count as a natural number and carry the harmonic sum and
growth estimates over the reals. The hundredth root of the slot count is
already large enough to absorb the logarithmic and constant factors.
-/

public section

namespace SixExp

private theorem small_power {N : ℕ} (hN : 2 ≤ N) :
    2000 * (1 + 15000 * (N:ℝ)) ≤ (sixS N:ℝ) ^ (1 / 100 : ℝ) := by
  have key : 2000 * (1 + 15000 * N) ≤ 2^(150*N) := by
    have h := Nat.mul_lt_mul_of_pos_left (Nat.lt_two_pow_self (n := 150*N-20))
      (show 0 < 2^20 by decide)
    rw [← pow_add, Nat.add_sub_of_le (by omega : 20 ≤ 150*N)] at h
    omega
  have id : (sixS N:ℝ) ^ (1/100:ℝ) = (2:ℝ) ^ (150*N) := by
    rw [sixS, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast_mul (by norm_num),
      ← Real.rpow_natCast (2:ℝ) (150*N)]
    push_cast
    congr 1
    ring
  rw [id]
  exact_mod_cast key

private theorem slot_large {N : ℕ} (hN : 2 ≤ N) :
    2000 * (1 + 15000 * (N:ℝ)) ≤ (sixS N:ℝ) := by
  have hs : (1:ℝ) ≤ sixS N := by
    exact_mod_cast (show 1 ≤ sixS N from Nat.one_le_pow _ _ (by decide))
  exact (small_power hN).trans
    ((Real.rpow_le_rpow_of_exponent_le hs (by norm_num : (1/100:ℝ) ≤ 1)).trans_eq
      (Real.rpow_one _))

private theorem harmonic_bounds {N : ℕ} (hN : 2 ≤ N) :
    150 / (1/(64*(N:ℝ))) ≤ Real.log (sixS N) ∧
      Real.log (sixS N) ≤ harmonic (sixS N - 1) ∧
      (harmonic (sixS N - 1):ℝ) ≤ 1 + 15000*(N:ℝ) := by
  have hn : 2 ≤ (N:ℝ) := by exact_mod_cast hN
  have hs : 15000*N < sixS N := Nat.lt_two_pow_self
  have hlog : Real.log (sixS N) = 15000 * N * Real.log 2 := by
    rw [sixS, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, Nat.cast_mul, Nat.cast_ofNat]
  refine ⟨?_,?_,?_⟩
  · rw [hlog, one_div, div_inv_eq_mul]
    linarith only [mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (Nat.cast_nonneg (α := ℝ) N), hn]
  · have h := log_add_one_le_harmonic (sixS N - 1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ sixS N)] at h
    exact h
  · refine (harmonic_le_one_add_log _).trans (add_le_add_right ?_ _)
    have hsub : 0 < ((sixS N - 1:ℕ):ℝ) := by exact_mod_cast (by omega : 0 < sixS N - 1)
    have hl := Real.log_le_log hsub (Nat.cast_le (α := ℝ) |>.mpr (Nat.sub_le (sixS N) 1))
    rw [hlog] at hl
    exact hl.trans (mul_le_of_le_one_right (by positivity) (by linarith [Real.log_two_lt_d9]))

theorem thm6_pair_count_proof {N₀ g : ℕ} (hN : 2 ≤ N₀) (hg : g ≤ 2 * Nat.log 2 (sixS N₀)) :
    (48 / 100 : ℝ) * sixS N₀ ≤ (sixS N₀ : ℝ) / 2 - 1 - g := by
  have hk : Nat.log 2 (sixS N₀) = 15000*N₀ := Nat.log_pow (by decide) _
  rw [hk] at hg
  have hg' : (g:ℝ) ≤ 2*(15000*(N₀:ℝ)) := by exact_mod_cast hg
  linarith only [slot_large hN, hg', Nat.cast_nonneg (α := ℝ) N₀]

private theorem pair_quotient {s h : ℝ} (hs : 1 ≤ s) (hh : 0 < h)
    (hsmall : 2000*h ≤ s^(1/100:ℝ)) :
    2 * s^(49/10:ℝ) ≤ s^6 / (1000*h*s) := by
  have hp : 0 < s := by linarith
  have hg := hsmall.trans (Real.rpow_le_rpow_of_exponent_le hs
    (by norm_num : (1/100:ℝ) ≤ 1/10))
  rw [le_div_iff₀ (by positivity)]
  calc
    _ = s^(49/10:ℝ) * (2000*h) * s := by ring
    _ ≤ s^(49/10:ℝ) * s^(1/10:ℝ) * s := by gcongr
    _ = s^6 := by
      rw [← Real.rpow_add hp, show (49/10:ℝ) + 1/10 = (5:ℕ) by norm_num, Real.rpow_natCast,
        ← pow_succ]

private theorem pair_estimates {s h : ℝ} (hs : 1 ≤ s) (hh : 0 < h)
    (hsmall : 2000*h ≤ s^(1/100:ℝ)) (h5 : 5 ≤ s^(1/100:ℝ)) :
    s^(49/10:ℝ) ≤ (⌊s^6/(1000*h*s)⌋₊:ℝ) ∧
    s^(499/100:ℝ) ≤ s^5/5 ∧ 2*s^6 + 1 ≤ s^(601/100:ℝ) := by
  have hp : 0 < s := by linarith
  refine ⟨?_,?_,?_⟩
  · have hq := pair_quotient hs hh hsmall
    linarith only [hq, Nat.lt_floor_add_one (s^6/(1000*h*s)),
      Real.one_le_rpow hs (by norm_num : (0:ℝ) ≤ 49/10)]
  · rw [le_div_iff₀ (by norm_num)]
    calc
      _ ≤ s^(499/100:ℝ)*s^(1/100:ℝ) := by gcongr
      _ = s^5 := by
        rw [← Real.rpow_add hp, show (499/100:ℝ) + 1/100 = (5:ℕ) by norm_num, Real.rpow_natCast]
  · calc
      _ ≤ s^6 * 5 := by linarith only [one_le_pow₀ (n := 6) hs]
      _ ≤ s^6 * s^(1/100:ℝ) := by gcongr
      _ = _ := by
        rw [← Real.rpow_natCast, ← Real.rpow_add hp]
        norm_num

private theorem count_exponents {s : ℝ} (hs : 1000 < s) :
    (49/10:ℝ)*(2*s-4) + 499/100*(48/100*s) = 121952/10000*s - 196/10 ∧
      1202/100*s < 121952/10000*s - 196/10 := by
  constructor
  · ring
  · linarith

private theorem count_surplus {m : ℕ} {B b : ℝ} (hm : 1000 < (m:ℝ))
    (hb : 48/100*(m:ℝ) ≤ b)
    (h1 : (m:ℝ)^(49/10:ℝ) ≤ B)
    (h2 : (m:ℝ)^(499/100:ℝ) ≤ (m:ℝ)^5/5)
    (h3 : 2*(m:ℝ)^6 + 1 ≤ (m:ℝ)^(601/100:ℝ)) :
    (2*(m:ℝ)^6 + 1)^(2*m) < B^(2*m-4) * ((m:ℝ)^5/5)^b := by
  have hp : 1 < (m:ℝ) := by linarith
  have hm' : 1000 < m := by exact_mod_cast hm
  have hb0 : 0 ≤ b := by linarith
  have hB : 0 ≤ B := le_trans (by positivity) h1
  calc
    _ ≤ ((m:ℝ)^(601/100:ℝ))^(2*m) := by gcongr
    _ < ((m:ℝ)^(49/10:ℝ))^(2*m-4) * ((m:ℝ)^(499/100:ℝ))^b := by
      rw [← Real.rpow_natCast _ (2*m), ← Real.rpow_natCast _ (2*m-4),
        ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity),
        ← Real.rpow_mul (by positivity), ← Real.rpow_add (by positivity)]
      apply Real.rpow_lt_rpow_of_exponent_lt hp
      rw [Nat.cast_sub (by omega : 4 ≤ 2*m)]
      push_cast
      linarith only [hb, (count_exponents hm).2]
    _ ≤ _ := by gcongr

theorem thm6_surplus_proof {N₀ : ℕ} (hN : 2 ≤ N₀) :
    (sixS N₀ : ℝ) ^ (49 / 10 : ℝ) ≤
        (⌊(sixA N₀ : ℝ) / (1000 * harmonic (sixS N₀ - 1) * sixS N₀)⌋₊ : ℝ) ∧
      (sixS N₀ : ℝ) ^ (499 / 100 : ℝ) ≤ (sixS N₀ : ℝ) ^ 5 / 5 ∧
      2 * (sixA N₀ : ℝ) + 1 ≤ (sixS N₀ : ℝ) ^ (601 / 100 : ℝ) ∧
      (49 / 10 : ℝ) * (2 * sixS N₀ - 4) + 499 / 100 * (48 / 100 * sixS N₀) =
        121952 / 10000 * sixS N₀ - 196 / 10 ∧
      1202 / 100 * (sixS N₀ : ℝ) < 121952 / 10000 * sixS N₀ - 196 / 10 ∧
      ∀ b : ℝ, 48 / 100 * (sixS N₀ : ℝ) ≤ b →
        (2 * (sixA N₀ : ℝ) + 1) ^ (2 * sixS N₀) <
          (⌊(sixA N₀ : ℝ) / (1000 * harmonic (sixS N₀ - 1) * sixS N₀)⌋₊ : ℝ) ^
              (2 * sixS N₀ - 4) * ((sixS N₀ : ℝ) ^ 5 / 5) ^ b := by
  have hs : 1000 < (sixS N₀:ℝ) := by
    linarith [slot_large hN, show 0 ≤ (N₀:ℝ) by positivity]
  obtain ⟨hlog,hh,hu⟩ := harmonic_bounds hN
  have hn : (2:ℝ) ≤ N₀ := by exact_mod_cast hN
  have hp : 0 < (harmonic (sixS N₀ - 1):ℝ) :=
    lt_of_lt_of_le (by positivity) (hlog.trans hh)
  have hsmall := small_power hN
  obtain ⟨ha,hb,hc⟩ := pair_estimates (s := (sixS N₀:ℝ)) (by linarith) hp
    (by linarith only [hu,hsmall]) (by linarith only [hn,hsmall])
  simp only [sixA, Nat.cast_pow]
  exact ⟨ha,hb,hc,(count_exponents hs).1,(count_exponents hs).2,
    fun _ h ↦ count_surplus hs h ha hb hc⟩

private theorem degree_energy {s h A B ε ν : ℝ} (hs : 1000 < s) (hA : s ≤ A)
    (hh : 0 < h) (hhs : 2000*h ≤ s) (hε : 0 < ε) (he : ε ≤ 1/100)
    (hεh : 150 ≤ ε*h) (hν : ν = 1/2 - ε/10)
    (hB : B + 1 ≤ 2*A/(1000*h*s)) :
    s * (B + 1) / (2 * A) ≤ 1 / (1000 * h) ∧ 1 / (1000 * h) < 6 / 100 * ε ∧
    2 * (2 * A * ν + s * (B + 1)) ≤ 2 * A ∧
    4 * A * ν + 2 + 2 * s ^ 2 * (B + 1) < 2 * A * (2 * s - 1) * ν / h ∧
    (1 - ε / 2) * A ≤ 2 * A * ν - 1 ∧
    2 * s * (B + 1) + 2 < (1 - ε / 2) * A ∧
    ∀ e : ℝ, 1 ≤ e → ((e - 1) - 2 * ε * e) * A ≤ (e - 1) * (2 * A * ν - 1) := by
  have ps : 0 < s := by linarith only [hs]
  have pa : 0 < A := ps.trans_le hA
  have pn : 1/3 ≤ ν := by linarith only [he,hν]
  have pn' : ν ≤ 1/2 := by linarith only [hε,hν]
  have ample : 1000 ≤ ε*A := by
    linarith only [mul_le_mul_of_nonneg_left (hhs.trans hA) hε.le, hεh]
  rw [le_div_iff₀ (by positivity)] at hB
  have slot : s*(B+1)/(2*A) ≤ 1/(1000*h) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [hB]
  have fraction : 1/(1000*h) < (6/100)*ε := by
    rw [div_lt_iff₀ (by positivity)]
    linarith only [hεh]
  have slots := (div_lt_iff₀ (by positivity : 0 < 2*A)).mp (slot.trans_lt fraction)
  have low : (1 - ε/2)*A ≤ 2*A*ν - 1 := by
    rw [hν]
    linarith only [ample]
  refine ⟨slot, fraction, ?_, ?_, low, ?_, ?_⟩
  · rw [hν]
    linarith only [slots,ample]
  · rw [lt_div_iff₀ hh]
    have first : (4*A*ν + 2)*h ≤ 4*A*h := by
      apply mul_le_mul_of_nonneg_right _ hh.le
      linarith only [mul_le_mul_of_nonneg_left pn' pa.le, hs, hA]
    have last : 2*A*s*(1/3) ≤ 2*A*(2*s-1)*ν := by
      have hdiff : 0 < 2*s - 1 := by linarith only [hs]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (by linarith only [hs]) (by positivity))
        pn (by norm_num) (by positivity)
    linarith only [first, last, mul_le_mul_of_nonneg_right hB ps.le,
      mul_le_mul_of_nonneg_left hhs pa.le, mul_pos ps pa]
  · linarith only [slots, mul_le_mul_of_nonneg_right he pa.le, hA, hs]
  · intro e he'
    have he0 : 0 < e := by linarith
    refine le_trans ?_ (mul_le_mul_of_nonneg_left low (sub_nonneg.mpr he'))
    apply le_trans _ (le_of_eq (mul_assoc (e-1) (1-ε/2) A))
    apply mul_le_mul_of_nonneg_right _ pa.le
    linarith only [mul_pos he0 hε,hε]

theorem thm6_window_checks_proof {N₀ : ℕ} (hN : 2 ≤ N₀) :
    let s : ℝ := sixS N₀
    let A : ℝ := sixA N₀
    let ε : ℝ := 1 / (64 * N₀)
    let ν : ℝ := 1 / 2 - ε / 10
    let h : ℝ := harmonic (sixS N₀ - 1)
    let B : ℝ := ⌊A / (1000 * h * s)⌋₊
    B + 1 ≤ 2 * A / (1000 * h * s) ∧ 150 / ε ≤ Real.log s ∧ Real.log s ≤ h ∧
      s * (B + 1) / (2 * A) ≤ 1 / (1000 * h) ∧ 1 / (1000 * h) < 6 / 100 * ε ∧
      2 * (2 * A * ν + s * (B + 1)) ≤ 2 * A ∧
      4 * A * ν + 2 + 2 * s ^ 2 * (B + 1) < 2 * A * (2 * s - 1) * ν / h ∧
      (1 - ε / 2) * A ≤ 2 * A * ν - 1 ∧
      2 * s * (B + 1) + 2 < (1 - ε / 2) * A ∧
      ∀ e : ℝ, 1 ≤ e → ((e - 1) - 2 * ε * e) * A ≤ (e - 1) * (2 * A * ν - 1) := by
  dsimp only
  have hn : (2:ℝ) ≤ N₀ := by exact_mod_cast hN
  have hs : 1000 < (sixS N₀:ℝ) := by linarith only [slot_large hN, hn]
  obtain ⟨hlog,hl,hu⟩ := harmonic_bounds hN
  have hh : 0 < (harmonic (sixS N₀ - 1):ℝ) :=
    lt_of_lt_of_le (by positivity) (hlog.trans hl)
  have hs1 : 1 ≤ (sixS N₀:ℝ) := by linarith only [hs]
  have hq := pair_quotient hs1 hh (by linarith only [hu, small_power hN])
  have hA : (sixS N₀:ℝ) ≤ (sixA N₀:ℝ) := by
    exact_mod_cast Nat.le_self_pow (by decide : 6 ≠ 0) (sixS N₀)
  have quot : 1 ≤ (sixA N₀:ℝ) / (1000 * harmonic (sixS N₀ - 1) * sixS N₀) := by
    rw [sixA, Nat.cast_pow]
    linarith only [hq, Real.one_le_rpow hs1 (by norm_num : (0:ℝ) ≤ 49/10)]
  have hB : (⌊(sixA N₀:ℝ) / (1000 * harmonic (sixS N₀ - 1) * sixS N₀)⌋₊:ℝ) + 1 ≤
      2 * (sixA N₀:ℝ) / (1000 * harmonic (sixS N₀ - 1) * sixS N₀) := by
    rw [mul_div_assoc]
    linarith only [quot, Nat.floor_le (le_trans zero_le_one quot)]
  have he : 0 < 1/(64*(N₀:ℝ)) := by positivity
  have hle : 1/(64*(N₀:ℝ)) ≤ 1/100 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith only [hn])
  refine ⟨hB, hlog, hl, degree_energy hs hA hh ?_ he hle ?_ rfl hB⟩
  · linarith only [slot_large hN,hu]
  · rw [mul_comm]
    exact (div_le_iff₀ he).mp (hlog.trans hl)

end SixExp
