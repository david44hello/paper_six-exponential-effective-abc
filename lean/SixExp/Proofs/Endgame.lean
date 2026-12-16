-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module


public import SixExp.Defs.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import SixExp.Proofs.Growth
import SixExp.Proofs.Budget
import SixExp.Proofs.Tail
import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

public section

namespace SixExp

set_option exponentiation.threshold 1024

theorem six_height (N : ℕ) (hN : 2 ≤ N) :
    (2 : ℝ)^(sixX N ^ 3) < Real.log (T 6 (65536*N)) := by
  rw [← Nat.cast_ofNat (n := 2), ← Nat.cast_pow]
  exact bound_six (s := sixS N) (B := sixB N) hN rfl rfl

theorem five_height (N : ℕ) (hN : 2 ≤ N) :
    (2 : ℝ)^(fiveX N ^ 3) < Real.log (T 5 (262144*N)) := by
  rw [← Nat.cast_ofNat (n := 2), ← Nat.cast_pow]
  exact bound_five (s := sixS N) (B := fiveB N) hN rfl rfl

/-- This implication uses the comparison conclusion at the specified parameter. -/
theorem comparison_bound {n X t a b c : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hab : a+b = c) (hcop : Nat.Coprime a b) (ht : 0 < t)
    (hlog : (2 : ℝ)^(X^3) < Real.log t) (hcomp : ComparisonConclusion (n+2) X) :
    (c:ℝ) ≤ max (t:ℝ) ((rad (a*b*c):ℝ) ^ (1 + 1/((n:ℝ)+1))) := by
  have hrad : 0 < rad (a*b*c) := Finset.prod_pos fun _ hp ↦ Nat.pos_of_mem_primeFactors hp
  have hc : 0 < c := by omega
  apply height_alternative (by positivity) (by positivity) (by positivity) hlog
  intro h
  simpa only [Nat.cast_add, Nat.cast_ofNat] using hcomp a b c ha hb hab hcop h

theorem six_bound (n a b c : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hab : a+b = c) (hcop : Nat.Coprime a b)
    (hcomp : ComparisonConclusion (n+2) (sixX (n+2))) :
    (c:ℝ) ≤ max (T 6 (65536*(n+2)):ℝ) ((rad (a*b*c):ℝ) ^ (1 + 1/((n:ℝ)+1))) :=
  comparison_bound ha hb hab hcop (by rw [T]; positivity) (six_height _ (by omega)) hcomp

theorem five_bound (n a b c : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hab : a+b = c) (hcop : Nat.Coprime a b)
    (hcomp : ComparisonConclusion (n+2) (fiveX (n+2))) :
    (c:ℝ) ≤ max (T 5 (262144*(n+2)):ℝ) ((rad (a*b*c):ℝ) ^ (1 + 1/((n:ℝ)+1))) :=
  comparison_bound ha hb hab hcop (by rw [T]; positivity) (five_height _ (by omega)) hcomp

private theorem scale_base {N : ℕ} (hN : 2 ≤ N) :
    1000 < sixS N ∧ 64*N ≤ sixS N := by
  have h : 15000*N < sixS N := Nat.lt_two_pow_self
  omega

private theorem choose_three_le {s : ℕ} (hs : 1000 < s) :
    (s+2).choose 3 ≤ s^3 := by
  have h := Nat.descFactorial_eq_factorial_mul_choose (s+2) 3
  norm_num [Nat.descFactorial, Nat.factorial] at h
  nlinarith [show s^2 ≤ s^3 from Nat.pow_le_pow_right (by omega) (by decide),
    show s ≤ s^3 from Nat.le_self_pow (by decide) _]

private theorem half_log {j z : ℕ} (ht : 0 < T j z) :
    (T j z : ℝ) / 2 < Real.log (T (j+1) z) := by
  rw [T, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  have hp : 0 < (T j z : ℝ) := by positivity
  linarith only [mul_lt_mul_of_pos_left Real.log_two_gt_d9 hp, hp]

theorem thm1_tail_constant_proof :
    (20 / 3 : ℝ) ^ 3 + 2 * (20 / 3) ^ 2 + 2 * (4 / 3) ^ 2 + 2 * (4 / 3) < 392 := by
  norm_num

theorem thm1_tail_392_proof {ι : Type*} (s : Finset ι) (x y : ι → ℝ) {ε Δ : ℝ}
    (hε : 0 < ε) (hx : ∀ i ∈ s, 0 ≤ x i) (hy : ∀ i ∈ s, 0 ≤ y i)
    (mx : ∑ i ∈ s, (x i) ^ 4 ≤ s.card * Δ ^ 4) (my : ∑ i ∈ s, (y i) ^ 4 ≤ s.card * Δ ^ 4) :
    ε ^ 2 * (∑ i ∈ s, ((if 3 / 20 * ε ≤ x i then x i * (ε + x i + y i) else 0) +
      (if 3 / 4 * ε ≤ x i then (2 * (x i) ^ 2 / ε) * (ε + y i) else 0))) ≤
      392 * s.card * Δ ^ 4 := by
  exact tail_sum s x y hε hx hy mx my

theorem thm1_markov_event_proof {ι : Type*} (s : Finset ι) (x y : ι → ℝ) {ε Δ : ℝ}
    (hε : 0 < ε) (hΔ : 0 ≤ Δ) (hr : Δ ≤ ε / 40)
    (mx : ∑ i ∈ s, (x i) ^ 4 ≤ s.card * Δ ^ 4) (my : ∑ i ∈ s, (y i) ^ 4 ≤ s.card * Δ ^ 4) :
    (1 - 2 * (5 / 12 : ℝ) ^ 4) * s.card ≤
      ((s.filter fun i ↦ x i ≤ 3 / 50 * ε ∧ y i ≤ 3 / 50 * ε).card : ℝ) := by
  exact good_fraction s x y hε hΔ hr mx my

theorem thm1_candidate_constant_proof :
    (∀ ε : ℝ, 1 - 2 * ((1 / 2 - ε / 10) + 6 / 100 * ε) = 8 / 100 * ε) ∧
      (14 / 10000 : ℝ) < (1 - 2 * (5 / 12) ^ 4) * (4 / 100) ^ 2 := by
  constructor
  · intro ε; ring
  · norm_num

theorem thm1_total_cost_constant_proof :
    (3 * 392 / 40 ^ 4 : ℝ) < 46 / 100000 ∧ (46 / 100000 : ℝ) < 14 / 10000 := by
  norm_num

theorem thm1_three_system_surplus_proof {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (x y : ι → ℝ)
    {ε Δ : ℝ} (hε : 0 < ε) (hΔ : 0 ≤ Δ) (hr : Δ ≤ ε / 40)
    (hx : ∀ i ∈ s, 0 ≤ x i) (hy : ∀ i ∈ s, 0 ≤ y i)
    (mx : ∑ i ∈ s, (x i) ^ 4 ≤ s.card * Δ ^ 4) (my : ∑ i ∈ s, (y i) ^ 4 ≤ s.card * Δ ^ 4) :
    3 * (∑ i ∈ s, ((if 3 / 20 * ε ≤ x i then x i * (ε + x i + y i) else 0) +
      (if 3 / 4 * ε ≤ x i then (2 * (x i) ^ 2 / ε) * (ε + y i) else 0))) <
      ((s.filter fun i ↦ x i ≤ 3 / 50 * ε ∧ y i ≤ 3 / 50 * ε).card : ℝ) * (ε / 25) ^ 2 := by
  exact joint_surplus s hs x y hε hΔ hr hx hy mx my

theorem thm1_delta_ratio_proof {N : ℕ} (hN : 2 ≤ N) :
    4 / (harmonic (sixS N - 1) : ℝ) < (1 / (64 * (N : ℝ))) / 40 := by
  exact harmonic_gain hN

theorem thm1_step1_proof {N : ℕ} (hN : 2 ≤ N) :
    20 / (64 * (N : ℝ)) + 3 / (sixA N : ℝ) < 1 / (2 * (N : ℝ)) ∧
      (2 * (64 * N) + sixS N) * (4 * sixS N + 1) < (1 / (64 * (N : ℝ))) * (sixA N : ℝ) ∧
      1 / (64 * (N : ℝ)) ≤ 1 / 128 := by
  obtain ⟨hs,he⟩ := scale_base hN
  have hn : 2 ≤ (N:ℝ) := by exact_mod_cast hN
  have ha := (scale_checks hs he (lower_budget hs).1).1
  refine ⟨?_, ?_, ?_⟩
  · simpa only [sixA, Nat.cast_pow] using contact_loss (s := sixS N) hN rfl
  · rw [one_div, ← div_eq_inv_mul, lt_div_iff₀ (by positivity), mul_comm]
    rw [Nat.mul_assoc] at ha
    exact_mod_cast ha
  · exact one_div_le_one_div_of_le (by norm_num) (by linarith)

theorem thm1_step2_proof {N : ℕ} (hN : 2 ≤ N) :
    2 * sixS N * ((4 * sixA N) ^ 2 ^ (2 * sixS N) + 2) < sixL N ∧
      12 * (64 * N) ^ 2 * sixA N < sixL N ∧
      4 / (sixL N : ℝ) ^ 8 < 1 / (2 * (64 * (N : ℝ))) ∧
      sixL N ^ 1000 < sixK N := by
  obtain ⟨hs,he⟩ := scale_base hN
  obtain ⟨_, hL, h8, _⟩ := scale_checks hs he (lower_budget hs).1
  have hn : 2 ≤ (N:ℝ) := by exact_mod_cast hN
  have hl : 0 < sixL N := by unfold sixL; positivity
  refine ⟨determinant_growth (s := sixS N) hN rfl, hL, ?_, interpolation_growth hs
    (threshold_growth (s := sixS N) hN rfl).1⟩
  rw [div_lt_div_iff₀ (by positivity) (by positivity), one_mul, ← mul_assoc]
  norm_num
  exact_mod_cast h8

theorem thm1_step3_proof {N : ℕ} (hN : 2 ≤ N) :
    3 * sixS N ^ 3 * 2 ^ sixS N < sixL N ∧ 4 * sixS N ^ 2 < sixL N ∧
      (sixS N + 2).choose 3 ≤ sixS N ^ 3 ∧ sixS N ^ 3 < sixL N ∧
      1000 * sixS N ^ 10 * 2 ^ (sixS N ^ 2) < 2 ^ (sixS N ^ 4) ∧
      (sixL N ^ (sixS N ^ 10)) ^ 1000 < sixB N ∧
      2 ^ (6 * (64 * N)) * sixS N < sixL N := by
  obtain ⟨hs,he⟩ := scale_base hN
  obtain ⟨_, _, _, h₁, h₂, h₃, h₄⟩ := scale_checks hs he (lower_budget hs).1
  have hB := (threshold_growth (s := sixS N) hN rfl).1
  refine ⟨h₁, h₂, choose_three_le hs, h₃, ?_, hB, h₄⟩
  rw [← pow_mul, ← pow_mul, pow_lt_pow_iff_right₀ (by decide : 1 < (2:ℕ))] at hB
  convert hB using 1
  ring

theorem sec1_radical_criterion_proof (n : ℕ) {c r : ℝ} (hc : 0 < c) (hr : 0 < r) :
    c ≤ r ^ (1 + 1 / ((n : ℝ) + 1)) ↔
      (1 - 1 / ((n : ℝ) + 2)) * Real.log c ≤ Real.log r := by
  rw [← Real.log_le_log_iff hc (Real.rpow_pos_of_pos hr _), Real.log_rpow hr]
  have hp : 0 < 1 + 1 / ((n:ℝ) + 1) := by positivity
  have inv : (1 + 1 / ((n:ℝ)+1)) * (1 - 1 / ((n:ℝ)+2)) = 1 := by field_simp; ring
  conv_rhs => rw [← mul_le_mul_iff_right₀ hp, ← mul_assoc, inv, one_mul]

theorem thm1_1_from_comparison_proof (n : ℕ) (hcomp : ComparisonConclusion (n + 2) (sixX (n + 2)))
    (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (habc : a + b = c) (hcop : Nat.Coprime a b) :
    (c : ℝ) ≤ max (T 6 (65536 * (n + 2)) : ℝ)
      ((rad (a * b * c) : ℝ) ^ (1 + 1 / ((n : ℝ) + 1))) := by
  exact six_bound n a b c ha hb habc hcop hcomp

theorem thm1_3_from_comparison_proof (n : ℕ) (hcomp : ComparisonConclusion (n + 2) (fiveX (n + 2)))
    (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (habc : a + b = c) (hcop : Nat.Coprime a b) :
    (c : ℝ) ≤ max (T 5 (262144 * (n + 2)) : ℝ)
      ((rad (a * b * c) : ℝ) ^ (1 + 1 / ((n : ℝ) + 1))) := by
  exact five_bound n a b c ha hb habc hcop hcomp

theorem thm2_1_window_degrees_proof {N g : ℕ} (hN : 2 ≤ N) (hg : g ≤ 2 * Nat.log 2 (sixS N)) :
    (2 * (2 * sixS N ^ 6)) ^ 2 ^ g < 2 ^ (sixS N ^ 3) ∧
      2 * (sixS N - 1) * ((2 * (2 * sixS N ^ 6)) ^ 2 ^ g + 1) < 2 ^ (sixS N ^ 3) := by
  rw [← Nat.mul_assoc]
  exact window_growth (s := sixS N) hN rfl hg

theorem thm1_step4_proof {N : ℕ} (hN : 2 ≤ N) :
    sixS N ^ 4 + 3 < T 1 (65536 * N) ∧
      sixB N ^ 6 < 2 ^ 2 ^ (sixS N ^ 4 + 3) ∧ 2 ^ 2 ^ (sixS N ^ 4 + 3) < T 3 (65536 * N) ∧
      sixX N ^ 3 = sixB N ^ 3 * sixK N ^ 60 ∧
      sixX N ^ 3 < 2 ^ (sixB N ^ 6) ∧ 2 ^ (sixB N ^ 6) < T 4 (65536 * N) ∧
      2 * 2 ^ (sixX N ^ 3) ≤ T 5 (65536 * N) ∧
      (T 5 (65536 * N) : ℝ) / 2 < Real.log (T 6 (65536 * N)) := by
  have hs := (scale_base hN).1
  have hg : sixS N ≤ sixS N ^ 4 := Nat.le_self_pow (by decide) _
  have hs4 : sixS N ^ 4 = 2^(15000*N*4) := (pow_mul 2 (15000*N) 4).symm
  have h1 : sixS N ^ 4 + 3 < T 1 (65536*N) := by
    have h : 6 * sixS N ^ 4 < T 1 (65536*N) := by
      rw [hs4]
      exact shift_three (b := 65536*N) (by omega)
    omega
  have h2 : sixB N ^ 6 < 2 ^ 2 ^ (sixS N ^ 4 + 3) := by
    unfold sixB
    rw [← pow_mul, Nat.mul_comm _ 6]
    exact Nat.pow_lt_pow_right (by decide) (shift_three le_rfl)
  have h3 : 2 ^ 2 ^ (sixS N ^ 4 + 3) < T 3 (65536 * N) :=
    Nat.pow_lt_pow_right (by decide) (Nat.pow_lt_pow_right (by decide) h1)
  have hB : 64 ≤ sixB N :=
    (le_trans (by omega : 64 ≤ sixS N) hg).trans
      (Nat.lt_two_pow_self.le.trans Nat.lt_two_pow_self.le)
  have h4 : sixX N ^ 3 < 2^(sixB N ^ 6) := channel_growth hB
  have h5 : 2^(sixB N ^ 6) < T 4 (65536*N) :=
    Nat.pow_lt_pow_right (by decide) (h2.trans h3)
  refine ⟨h1, h2, h3, ?_, h4, h5, ?_, half_log (by rw [T]; positivity)⟩
  · unfold sixX sixNch
    rw [mul_pow, ← pow_mul, Nat.mul_comm]
  · rw [Nat.mul_comm 2, ← pow_succ]
    exact Nat.pow_le_pow_right (by decide) (h4.trans h5)

theorem thm1_3_checks_proof {N : ℕ} (hN : 2 ≤ N) :
    1000 * sixS N ^ 13 < sixS N ^ 14 ∧
      (fiveL N ^ (sixS N ^ 10)) ^ 1000 < fiveB N ∧
      3 * sixS N ^ 3 * 2 ^ sixS N < fiveL N ∧
      2 ^ (6 * (64 * N)) * sixS N < fiveL N ∧
      12 * (64 * N) ^ 2 * sixA N < fiveL N ∧
      8 * (64 * N) < fiveL N ^ 8 ∧
      fiveL N ^ 1000 < fiveK N ∧
      6 * sixS N ^ 14 < T 1 (262144 * N) ∧
      fiveB N ^ 6 < T 2 (262144 * N) ∧
      fiveX N ^ 3 < T 3 (262144 * N) ∧
      (2 : ℝ) ^ (fiveX N ^ 3) < Real.log (T 5 (262144 * N)) := by
  obtain ⟨hs,he⟩ := scale_base hN
  obtain ⟨_, hL, h8, h₁, _, _, h₂⟩ := scale_checks hs he (lower_budget hs).2
  have hB := (threshold_growth (s := sixS N) hN rfl).2
  have h3 : 6 * sixS N ^ 14 < T 1 (262144 * N) := by
    rw [sixS, ← pow_mul]
    exact shift_three (b := 262144*N) (by omega)
  have h4 : fiveB N ^ 6 < T 2 (262144 * N) := by
    rw [fiveB, ← pow_mul, Nat.mul_comm _ 6]
    exact Nat.pow_lt_pow_right (by decide) h3
  have h64 : 64 ≤ fiveB N :=
    (le_trans (by omega : 64 ≤ sixS N) (Nat.le_self_pow (by decide : 14 ≠ 0) _)).trans
      Nat.lt_two_pow_self.le
  refine ⟨?_, hB, h₁, h₂, hL, h8, interpolation_growth hs hB, h3, h4,
    (channel_growth h64).trans (Nat.pow_lt_pow_right (by decide) h4), five_height N hN⟩
  rw [Nat.mul_comm, show sixS N ^ 14 = sixS N ^ 13 * sixS N from pow_succ _ _]
  exact Nat.mul_lt_mul_of_pos_left hs (by positivity)

open Finset in
theorem thm2_1_wronskian_product_proof {a g : ℕ} (ha : 1 ≤ a) (b d : ℕ → ℕ) (hb0 : b 0 = a)
    (hstep : ∀ k, b (k + 1) = b k * (d k + 1)) (hd : ∀ k, d k ≤ b k) :
    ∏ k ∈ range g, (d k + 1) ≤ (2 * a) ^ 2 ^ g := by
  have bound (k : ℕ) : (∏ i ∈ range k, (d i + 1)) ≤ b k ∧ 2 * b k ≤ (2*a)^(2^k) := by
    induction k with
    | zero => simpa [hb0]
    | succ k ih =>
      have hk : 1 ≤ b k := by
        refine le_trans ?_ ih.1
        exact Finset.one_le_prod (fun i _ ↦ Nat.le_add_left _ _)
      rw [prod_range_succ, hstep, pow_succ 2, pow_mul]
      refine ⟨Nat.mul_le_mul_right _ ih.1, ?_⟩
      calc
        _ ≤ (2 * b k)^2 := by nlinarith [Nat.mul_le_mul_left (b k) (hd k)]
        _ ≤ _ := Nat.pow_le_pow_left ih.2 _
  exact (bound g).1.trans ((by omega : b g ≤ 2 * b g).trans (bound g).2)

end SixExp
