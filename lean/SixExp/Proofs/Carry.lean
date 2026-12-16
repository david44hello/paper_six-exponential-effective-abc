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

import Mathlib.Data.Nat.Choose.Dvd
public import Mathlib.Algebra.Field.ZMod

public section

namespace SixExp
open Finset

private theorem choose_last (p : ℕ) [hp : Fact p.Prime] {k : ℕ} (hk : k < p) :
    ((p-1).choose k : ZMod p) = (-1)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hz : (p.choose (k+1) : ZMod p) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr (hp.out.dvd_choose_self (by omega) hk)
    have hpascal := Nat.choose_succ_succ (p-1) k
    simp only [Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega : 1 ≤ p)] at hpascal
    rw [hpascal, Nat.cast_add, ih (by omega)] at hz
    rw [pow_succ, mul_neg_one]
    exact eq_neg_of_add_eq_zero_right hz

theorem sec3_carry_binomial_proof (p : ℕ) [hp : Fact p.Prime] {h : ℕ} (h1 : 1 ≤ h) (hp1 : h < p) :
    ((p.choose h : ℚ) / p = ((p - 1).choose (h - 1) : ℚ) / h) ∧
      ((p.choose h / p : ℕ) : ZMod p) = (-1 : ZMod p) ^ (h - 1) / (h : ZMod p) := by
  have pp : 0 < p := hp.out.pos
  have hpq : (p:ℚ) ≠ 0 := by positivity
  have hhq : (h:ℚ) ≠ 0 := by positivity
  have base := Nat.add_one_mul_choose_eq (p-1) (h-1)
  rw [Nat.sub_add_cancel pp, Nat.sub_add_cancel h1] at base
  constructor
  · apply (div_eq_div_iff hpq hhq).mpr
    rw [mul_comm _ (p:ℚ), ← Nat.cast_mul, ← Nat.cast_mul, base]
  · have hn : (h:ZMod p) ≠ 0 :=
      mt (ZMod.natCast_eq_zero_iff _ _).mp (Nat.not_dvd_of_pos_of_lt h1 hp1)
    have hdiv := hp.out.dvd_choose_self (by omega : h ≠ 0) hp1
    have hnat : (p.choose h / p) * h = (p-1).choose (h-1) := by
      apply Nat.eq_of_mul_eq_mul_left pp
      rw [← Nat.mul_assoc, Nat.mul_div_cancel' hdiv, base]
    apply (eq_div_iff hn).mpr
    rw [← Nat.cast_mul, hnat, choose_last _ (by omega)]

theorem thm2_3_loss_amplification_proof (n : ℕ) (kind : ℕ → Bool) (ℓ : ℕ → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (_h0 : 0 ≤ ℓ 0)
    (hstep : ∀ i < n, ℓ (i + 1) ≤ (if kind i then 2 else 1) * ℓ i + c) :
    ℓ n ≤ 2 ^ ((range n).filter fun i ↦ kind i = true).card *
      (ℓ 0 + c * (((range n).filter fun i ↦ kind i = false).card + 1)) := by
  suffices ℓ n + c ≤ 2 ^ ((range n).filter fun i ↦ kind i = true).card *
      (ℓ 0 + c * (((range n).filter fun i ↦ kind i = false).card + 1)) from
    (le_add_of_nonneg_right hc).trans this
  induction n with
  | zero => simp
  | succ n ih =>
    have prev := ih fun i hi ↦ hstep i (by omega)
    have step := hstep n (by omega)
    have hn : ∀ b, n ∉ (range n).filter (fun i ↦ kind i = b) := by simp
    cases he : kind n with
    | false =>
      simp only [he, Bool.false_eq_true, ite_false, one_mul] at step
      rw [range_add_one, filter_insert, filter_insert]
      simp only [he, Bool.false_eq_true, ite_false, ite_true, card_insert_of_notMem (hn false),
        Nat.cast_add, Nat.cast_one]
      have hpow : 1 ≤ (2:ℝ) ^ ((range n).filter fun i ↦ kind i = true).card :=
        one_le_pow₀ (by norm_num)
      linarith only [prev, step, mul_le_mul_of_nonneg_right hpow hc]
    | true =>
      simp only [he, ite_true] at step
      rw [range_add_one, filter_insert, filter_insert]
      simp only [he, Bool.true_eq_false, ite_false, ite_true, card_insert_of_notMem (hn true), pow_succ]
      linarith only [prev, step]

theorem thm2_3_consequences_proof :
    (∀ (k : ℕ) {ε A s b₀ : ℝ}, 0 < b₀ → 0 < ε * A + 2 * s →
        1 / 2 ≤ 2 ^ (k + 1) * (ε * A + 2 * s) / b₀ →
        b₀ / (4 * (ε * A + 2 * s)) ≤ 2 ^ k) ∧
      (∀ {N : ℕ}, 2 ≤ N →
        4 * ((1 / (64 * (N : ℝ))) * sixA N + 2 * sixS N) <
          (1 + (1 / (64 * (N : ℝ))) / 2) * sixA N) := by
  constructor
  · intro k ε A s b₀ hb hx h
    rw [le_div_iff₀ hb, pow_succ] at h
    rw [div_le_iff₀ (by positivity)]
    linarith only [h]
  intro N hN
  have hn : (2:ℝ) ≤ N := by exact_mod_cast hN
  have he : 1 / (64 * (N:ℝ)) ≤ 1/128 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hs : 15000*N < sixS N := Nat.lt_two_pow_self
  have hlarge : 16 * sixS N < sixA N := by
    calc
      _ < sixS N * sixS N := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
      _ = sixS N ^ 2 := (pow_two _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 6)
  have hA : 16 * (sixS N:ℝ) < sixA N := by exact_mod_cast hlarge
  linarith only [mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α := ℝ) (sixA N)),
    hA, Nat.cast_nonneg (α := ℝ) (sixS N)]

end SixExp
