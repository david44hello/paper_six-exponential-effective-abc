-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module


public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

public section

namespace SixExp

/-- Multiplying by the square of the tolerance gives a homogeneous fourth-degree
bound. Young's inequality lets us charge the two fourth moments separately. -/
theorem tail_point {ε x y : ℝ} (hε : 0 < ε) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ε ^ 2 * ((if 3 / 20 * ε ≤ x then x * (ε + x + y) else 0) +
      (if 3 / 4 * ε ≤ x then (2*x^2 / ε) * (ε + y) else 0)) ≤
      380 * x^4 + 12 * y^4 := by
  have first :
      ε^2 * (if 3 / 20 * ε ≤ x then x * (ε + x + y) else 0) ≤
      (20/3*x)^2 * (x * (20/3*x + x + y)) := by
    split
    · have : ε ≤ 20/3*x := by linarith
      gcongr
    · rw [mul_zero]
      positivity
  have second :
      ε^2 * (if 3 / 4 * ε ≤ x then (2*x^2 / ε) * (ε + y) else 0) ≤
      2*x^2 * (4/3*x) * (4/3*x + y) := by
    split
    · have : ε ≤ 4/3*x := by linarith
      calc
        _ = 2*x^2 * ε * (ε + y) := by field_simp
        _ ≤ _ := by gcongr
    · rw [mul_zero]
      positivity
  have young : 4*x^3*y ≤ 3*x^4 + y^4 := by
    linarith only [mul_nonneg (sq_nonneg (x-y)) (show 0 ≤ 3*x^2 + 2*x*y + y^2 by positivity)]
  rw [mul_add]
  linarith only [first, second, young, show 0 ≤ x^4 by positivity, show 0 ≤ y^4 by positivity]

/-- Summed estimate for any finite grid, with the two support conditions intact. -/
theorem tail_sum {ι : Type*} (s : Finset ι) (x y : ι → ℝ) {ε Δ : ℝ}
    (hε : 0 < ε) (hx : ∀ i ∈ s, 0 ≤ x i) (hy : ∀ i ∈ s, 0 ≤ y i)
    (mx : ∑ i ∈ s, (x i)^4 ≤ s.card * Δ^4) (my : ∑ i ∈ s, (y i)^4 ≤ s.card * Δ^4) :
    ε^2 * (∑ i ∈ s, ((if 3 / 20 * ε ≤ x i then x i * (ε + x i + y i) else 0) +
      (if 3 / 4 * ε ≤ x i then (2*(x i)^2 / ε) * (ε + y i) else 0))) ≤
      392 * s.card * Δ^4 := by
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum fun i hi ↦ tail_point hε (hx i hi) (hy i hi)).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  linarith only [mx, my]

/-- A simultaneous fourth-moment Markov estimate, with no independence assumption. -/
theorem good_fraction {ι : Type*} (s : Finset ι) (x y : ι → ℝ) {ε Δ : ℝ}
    (hε : 0 < ε) (hΔ : 0 ≤ Δ) (hr : Δ ≤ ε / 40)
    (mx : ∑ i ∈ s, (x i)^4 ≤ s.card * Δ^4) (my : ∑ i ∈ s, (y i)^4 ≤ s.card * Δ^4) :
    (1 - 2 * (5/12:ℝ)^4) * s.card ≤
      ((s.filter fun i ↦ x i ≤ 3/50*ε ∧ y i ≤ 3/50*ε).card : ℝ) := by
  have point (i : ι) :
      (3/50*ε)^4 ≤ (if x i ≤ 3/50*ε ∧ y i ≤ 3/50*ε then (1:ℝ) else 0) * (3/50*ε)^4 +
        (x i)^4 + (y i)^4 := by
    split
    · rw [one_mul]
      exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))
    · rename_i h
      rw [zero_mul, zero_add]
      rcases not_and_or.mp h with hx | hy
      · exact le_add_of_le_of_nonneg (by gcongr; exact le_of_not_ge hx) (by positivity)
      · exact le_add_of_nonneg_of_le (by positivity) (by gcongr; exact le_of_not_ge hy)
  have bound := Finset.sum_le_sum (s := s) fun i _ ↦ point i
  rw [Finset.sum_const, nsmul_eq_mul, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.sum_mul, Finset.sum_boole] at bound
  have scale : s.card * Δ^4 ≤ s.card * (ε/40)^4 := by gcongr
  apply le_of_mul_le_mul_right _ (show 0 < (3/50*ε)^4 by positivity)
  linarith only [mx, my, scale, bound]

/-- The good base square outweighs the three exceptional counts. -/
theorem joint_surplus {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (x y : ι → ℝ)
    {ε Δ : ℝ} (hε : 0 < ε) (hΔ : 0 ≤ Δ) (hr : Δ ≤ ε / 40)
    (hx : ∀ i ∈ s, 0 ≤ x i) (hy : ∀ i ∈ s, 0 ≤ y i)
    (mx : ∑ i ∈ s, (x i)^4 ≤ s.card * Δ^4) (my : ∑ i ∈ s, (y i)^4 ≤ s.card * Δ^4) :
    3 * (∑ i ∈ s, ((if 3 / 20 * ε ≤ x i then x i * (ε + x i + y i) else 0) +
      (if 3 / 4 * ε ≤ x i then (2*(x i)^2 / ε) * (ε + y i) else 0))) <
      ((s.filter fun i ↦ x i ≤ 3/50*ε ∧ y i ≤ 3/50*ε).card : ℝ) * (ε/25)^2 := by
  have good := good_fraction s x y hε hΔ hr mx my
  have bad := tail_sum s x y hε hx hy mx my
  have pos : 0 < (s.card:ℝ) := by exact_mod_cast hs.card_pos
  have scale : s.card * Δ^4 ≤ s.card * (ε/40)^4 := by gcongr
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ ε^2 by positivity)
  linarith only [mul_le_mul_of_nonneg_right good (show 0 ≤ ε^4 by positivity),
    bad, scale, show 0 < s.card * ε^4 by positivity]

end SixExp
