-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SixExp.Defs.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Theorem 3: harmonic fluctuations (§4)

Proofs of the rows `thm3_1_superadditive`, `thm3_uniform_variance`, `thm3_2_leading_digit`,
`thm3_2_fiber_mean`, `thm3_2_fiber_mean_one` of `SixExp.Paper.Statements`.
-/

public section
namespace SixExp

open Real Finset

/-- The sum `0 + 1 + ⋯ + (n-1)`, computed in `ℝ`. -/
theorem harm_sum_range_cast (n : ℕ) : ∑ i ∈ range n, (i : ℝ) = n * ((n : ℝ) - 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]; push_cast; ring

/-- The same sum, written as `(n² - n)/2`. -/
theorem harm_inner (n : ℕ) : ∑ i ∈ range n, (i : ℝ) = ((n : ℝ) ^ 2 - n) / 2 := by
  rw [harm_sum_range_cast]; ring

/-- The second moment of `{0, …, n-1}` about an arbitrary centre `c`. -/
theorem harm_sum_range_sq_sub (n : ℕ) (c : ℝ) :
    ∑ i ∈ range n, ((i : ℝ) - c) ^ 2 =
      n * ((n : ℝ) - 1) * (2 * n - 1) / 6 - c * n * ((n : ℝ) - 1) + n * c ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]; push_cast; ring

theorem thm3_1_superadditive_proved (s : ℕ) (w : ℕ → ℝ)
    (hw : ∀ i j, 1 ≤ i → 1 ≤ j → i + j < s → w i + w j ≤ w (i + j))
    {j : ℕ} (hj : 1 ≤ j) (hjs : j < s) :
    (j : ℝ) * w 1 ≤ w j ∧ ∀ t : ℝ, 0 ≤ t → ((j : ℝ) * w 1 - w j) * t ≤ 0 := by
  have key : (j : ℝ) * w 1 ≤ w j := by
    induction j, hj using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      have h1 := ih (by omega)
      have h2 := hw k 1 hk le_rfl hjs
      push_cast
      linarith
  refine ⟨key, fun t ht => ?_⟩
  have hneg : (j : ℝ) * w 1 - w j ≤ 0 := by linarith
  nlinarith

theorem thm3_uniform_variance_proved {M : ℕ} (hM : 1 ≤ M) :
    (∑ i ∈ range M, (i : ℝ)) / M = ((M : ℝ) - 1) / 2 ∧
      (∑ i ∈ range M, ((i : ℝ) - ((M : ℝ) - 1) / 2) ^ 2) / M = ((M : ℝ) ^ 2 - 1) / 12 ∧
      (((M : ℝ) - 1) / 2) ^ 2 / 3 ≤ ((M : ℝ) ^ 2 - 1) / 12 := by
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  refine ⟨?_, ?_, ?_⟩
  · rw [harm_sum_range_cast]; field_simp
  · rw [harm_sum_range_sq_sub]; field_simp; ring
  · nlinarith

/-- `(a q - 1) / q = a - 1` for `a, q ≥ 1`. -/
theorem harm_mul_sub_one_div {a q : ℕ} (ha : 1 ≤ a) (hq : 1 ≤ q) : (a * q - 1) / q = a - 1 := by
  obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
  apply Nat.div_eq_of_lt_le
  · rw [Nat.add_sub_cancel, add_mul, one_mul]; omega
  · rw [Nat.add_sub_cancel, add_mul, one_mul]; omega

/-- `(b p - 1) mod p = p - 1` for `b ≥ 1`, `p ≥ 1`. -/
theorem harm_mul_sub_one_mod {b p : ℕ} (hb : 1 ≤ b) (hp : 1 ≤ p) : (b * p - 1) % p = p - 1 := by
  obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
  have h : (c + 1) * p - 1 = (p - 1) + c * p := by rw [add_mul, one_mul]; omega
  rw [h, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]

/-- Digitwise domination by `d p^e - 1` when `1 ≤ d < p`: its base-`p` digits are `p - 1` below
position `e`, `d - 1` at position `e`, and `0` above. -/
theorem harm_digit_le {p e d r : ℕ} (hp : 2 ≤ p) (hd1 : 1 ≤ d) (hdp : d < p)
    (hr : r ≤ d * p ^ e - 1) (i : ℕ) : r / p ^ i % p ≤ (d * p ^ e - 1) / p ^ i % p := by
  have hpi : 1 ≤ p ^ i := Nat.one_le_pow _ _ (by omega)
  rcases lt_trichotomy i e with hi | rfl | hi
  · have hmod : (d * p ^ e - 1) / p ^ i % p = p - 1 := by
      obtain ⟨k, rfl⟩ : ∃ k, e = i + k + 1 := ⟨e - i - 1, by omega⟩
      have h1 : d * p ^ (i + k + 1) = (d * p ^ k * p) * p ^ i := by ring
      have hdk : 1 ≤ d * p ^ k := Nat.one_le_iff_ne_zero.mpr (by positivity)
      have hdkp : 1 ≤ d * p ^ k * p := Nat.one_le_iff_ne_zero.mpr (by positivity)
      rw [h1, harm_mul_sub_one_div hdkp hpi, harm_mul_sub_one_mod hdk (by omega)]
    have hlt : r / p ^ i % p < p := Nat.mod_lt _ (by omega)
    omega
  · have hq : (d * p ^ i - 1) / p ^ i = d - 1 := harm_mul_sub_one_div hd1 hpi
    rw [hq, Nat.mod_eq_of_lt (show d - 1 < p by omega)]
    calc r / p ^ i % p ≤ r / p ^ i := Nat.mod_le _ _
      _ ≤ (d * p ^ i - 1) / p ^ i := Nat.div_le_div_right hr
      _ = d - 1 := hq
  · have hpe : 0 < p ^ e := by positivity
    have hlt1 : d * p ^ e < p ^ (e + 1) := by rw [pow_succ]; nlinarith
    have hlt2 : p ^ (e + 1) ≤ p ^ i := Nat.pow_le_pow_right (by omega) hi
    have hlt : d * p ^ e - 1 < p ^ i := by omega
    rw [Nat.div_eq_of_lt hlt, Nat.div_eq_of_lt (by omega)]

theorem thm3_2_leading_digit_proved {p K : ℕ} (hp : 2 ≤ p) (hK : 2 ≤ K) :
    K / p ^ Nat.log p K * p ^ Nat.log p K - 1 ≤ K ∧
      K + 1 ≤ 2 * (K / p ^ Nat.log p K * p ^ Nat.log p K) ∧
      K ≤ 4 * (K / p ^ Nat.log p K * p ^ Nat.log p K - 1) ∧
      ∀ r ≤ K / p ^ Nat.log p K * p ^ Nat.log p K - 1, ∀ i : ℕ,
        r / p ^ i % p ≤ (K / p ^ Nat.log p K * p ^ Nat.log p K - 1) / p ^ i % p := by
  have hPpos : 0 < p ^ Nat.log p K := by positivity
  have hPK : p ^ Nat.log p K ≤ K := Nat.pow_log_le_self p (by omega)
  have hKlt : K < p ^ Nat.log p K * p := by
    have := Nat.lt_pow_succ_log_self (by omega : 1 < p) K
    rwa [Nat.succ_eq_add_one, pow_succ] at this
  have hd1 : 1 ≤ K / p ^ Nat.log p K := Nat.div_pos hPK hPpos
  have hdp : K / p ^ Nat.log p K < p :=
    (Nat.div_lt_iff_lt_mul hPpos).mpr (by rw [mul_comm]; exact hKlt)
  have hdP : K / p ^ Nat.log p K * p ^ Nat.log p K ≤ K := Nat.div_mul_le_self K _
  have hKd : K < K / p ^ Nat.log p K * p ^ Nat.log p K + p ^ Nat.log p K := by
    have h1 := Nat.div_add_mod K (p ^ Nat.log p K)
    have h2 := Nat.mod_lt K hPpos
    rw [mul_comm]
    omega
  have hPT : p ^ Nat.log p K ≤ K / p ^ Nat.log p K * p ^ Nat.log p K :=
    Nat.le_mul_of_pos_left _ hd1
  refine ⟨by omega, by omega, by omega, fun r hr i => harm_digit_le hp hd1 hdp hr i⟩

theorem thm3_2_fiber_mean_proved {K t : ℕ} {C : ℝ} (hC : 0 ≤ C) (n : ℕ → ℕ)
    (hn : ∀ k ≤ K, 1 ≤ n k) (hnt : ∀ r ≤ t, 1 + C * ((t : ℝ) - r) ≤ n r)
    (htK : t ≤ K) (ht1 : K + 1 ≤ 2 * (t + 1)) (ht4 : K ≤ 4 * t) :
    C * K / 32 ≤ (∑ k ∈ range (K + 1), ∑ i ∈ range (n k), (i : ℝ)) /
      (∑ k ∈ range (K + 1), (n k : ℝ)) := by
  have hS : ∑ k ∈ range (K + 1), ∑ i ∈ range (n k), (i : ℝ) =
      (∑ k ∈ range (K + 1), (n k : ℝ) ^ 2 - ∑ k ∈ range (K + 1), (n k : ℝ)) / 2 := by
    simp_rw [harm_inner]
    rw [← sum_div, sum_sub_distrib]
  have hCS : (∑ k ∈ range (K + 1), (n k : ℝ)) ^ 2 ≤
      ((K : ℝ) + 1) * ∑ k ∈ range (K + 1), (n k : ℝ) ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := range (K + 1)) (f := fun k => (n k : ℝ))
    simpa using this
  have hlow : ((K : ℝ) + 1) + C * ((t : ℝ) * (t + 1) / 2) ≤ ∑ k ∈ range (K + 1), (n k : ℝ) := by
    have h1 : ∑ k ∈ range (t + 1), C * ((t : ℝ) - k) ≤ ∑ k ∈ range (t + 1), ((n k : ℝ) - 1) :=
      sum_le_sum fun k hk => by
        have := hnt k (by simp at hk; omega)
        linarith
    have h2 : ∑ k ∈ range (t + 1), ((n k : ℝ) - 1) ≤ ∑ k ∈ range (K + 1), ((n k : ℝ) - 1) :=
      sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr (by omega)) fun k hk _ => by
        have h := hn k (by simp at hk; omega)
        have h' : (1 : ℝ) ≤ n k := by exact_mod_cast h
        linarith
    have h3 : ∑ k ∈ range (t + 1), C * ((t : ℝ) - k) = C * ((t : ℝ) * (t + 1) / 2) := by
      rw [← mul_sum, sum_sub_distrib, harm_sum_range_cast]
      simp only [sum_const, card_range, nsmul_eq_mul]
      push_cast
      ring
    have h4 : ∑ k ∈ range (K + 1), ((n k : ℝ) - 1) =
        ∑ k ∈ range (K + 1), (n k : ℝ) - ((K : ℝ) + 1) := by
      rw [sum_sub_distrib]
      simp
    linarith
  rw [hS]
  generalize ∑ k ∈ range (K + 1), (n k : ℝ) ^ 2 = Q at *
  generalize ∑ k ∈ range (K + 1), (n k : ℝ) = N at *
  have htt : (0 : ℝ) ≤ (t : ℝ) * (t + 1) / 2 := by positivity
  have hNpos : 0 < N := by nlinarith
  rw [le_div_iff₀ hNpos]
  have htR : (K : ℝ) ≤ 4 * t := by exact_mod_cast ht4
  have ht1R : (K : ℝ) + 1 ≤ 2 * (t + 1) := by exact_mod_cast ht1
  have hK0 : (0 : ℝ) ≤ K := by positivity
  have ht0 : (0 : ℝ) ≤ t := by positivity
  have hprod : (K : ℝ) * (K + 1) ≤ 8 * ((t : ℝ) * (t + 1)) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr htR) (by positivity : (0 : ℝ) ≤ K + 1),
      mul_nonneg (sub_nonneg.mpr ht1R) ht0]
  have hCprod : C * ((K : ℝ) * (K + 1)) ≤ C * (8 * ((t : ℝ) * (t + 1))) :=
    mul_le_mul_of_nonneg_left hprod hC
  have e1 : N * (C * ((t : ℝ) * (t + 1) / 2)) ≤ N * (N - ((K : ℝ) + 1)) :=
    mul_le_mul_of_nonneg_left (by linarith) hNpos.le
  have e2 : N * (C * ((K : ℝ) * (K + 1))) ≤ N * (C * (8 * ((t : ℝ) * (t + 1)))) :=
    mul_le_mul_of_nonneg_left hCprod hNpos.le
  have hK1 : (0 : ℝ) < K + 1 := by positivity
  have hmain : ((K : ℝ) + 1) * (C * K / 32 * N) ≤ ((K : ℝ) + 1) * ((Q - N) / 2) := by
    nlinarith
  exact le_of_mul_le_mul_left hmain hK1

theorem thm3_2_fiber_mean_one_proved {C : ℝ} (hC : 0 ≤ C) (n : ℕ → ℕ)
    (h0 : 1 + C ≤ n 0) (h1 : 1 ≤ n 1) :
    C / 4 ≤ (∑ k ∈ range 2, ∑ i ∈ range (n k), (i : ℝ)) / (∑ k ∈ range 2, (n k : ℝ)) := by
  simp only [sum_range_succ, sum_range_zero, zero_add, harm_inner]
  have h1R : (1 : ℝ) ≤ n 1 := by exact_mod_cast h1
  generalize (n 0 : ℝ) = a at *
  generalize (n 1 : ℝ) = b at *
  have hpos : 0 < a + b := by linarith
  rw [le_div_iff₀ hpos]
  have hx : (0 : ℝ) ≤ a - 1 - C := by linarith
  nlinarith [mul_nonneg hC hx, sq_nonneg (a - 1 - C), sq_nonneg (C - (b - 1) / 2),
    sq_nonneg (b - 1)]

end SixExp
