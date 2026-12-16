-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.Field.ZMod

/-!
# Definitions

Definitions used in the statements of *Six-Exponential Effective abc Scale Slashed by Ten Orders
of Magnitude*.

* `T j z`: the tower `T₀(z) = z`, `T_{j+1}(z) = 2^{T_j(z)}` (paper §1.1).
* `rad n`: the product of the distinct primes dividing `n`.
* `sixS N`, …, `sixX N`: the Level 1–4 parameters of Table 2 at `s = 2^{15000 N}` (paper §2,
  proof of Theorem 1(1)): `A = s⁶`, `L = 2^{2^{s²}}`, `B = 2^{2^{s⁴}}`, `K = 2^{B⁵}`,
  `n_ch = K²⁰`, `X = n_ch · B`.
* `fiveL N`, …, `fiveX N`: the same parameters in the five-level bridge of Theorem 1(3):
  `L = 2^{s³}`, `B = 2^{s¹⁴}`, `K = 2^{B⁵}`, `n_ch = K²⁰`, `X = n_ch · B`.
* `ComparisonConclusion N X`: the conclusion of the paper's own comparison step, its rerun of the
  rational specialization of [V, Appendix A] at the new scale (paper §2): for coprime positive
  `a + b = c` with `log c > 2^{X³}`, one has `log rad(abc) ≥ (1 - 1/N) log c`. It is not a cited
  theorem and it is not formalized here; it enters the last step of Theorem 1(1) and of
  Theorem 1(3) as an explicit hypothesis.
* `lemB1Coeff p ρ j`: the coefficient `c_j` of eq. (B.2) in Lemma B.1.
-/

@[expose] public section

namespace SixExp

/-- The tower `T₀(z) = z`, `T_{j+1}(z) = 2^{T_j(z)}` (paper §1.1). -/
def T : ℕ → ℕ → ℕ
  | 0, z => z
  | j + 1, z => 2 ^ T j z

/-- The radical of `n`: the product of the distinct primes dividing `n` (`rad 0 = 1`). -/
def rad (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, p

/-- Level 1 of Theorem 1(1): the Witt length `s = 2^{15000 N}`. -/
def sixS (N : ℕ) : ℕ := 2 ^ (15000 * N)

/-- `A = s⁶`. -/
def sixA (N : ℕ) : ℕ := sixS N ^ 6

/-- Levels 2–3 of Theorem 1(1): `L = 2^{2^{s²}}`. -/
def sixL (N : ℕ) : ℕ := 2 ^ 2 ^ (sixS N ^ 2)

/-- Levels 2–3 of Theorem 1(1): `B = 2^{2^{s⁴}}`. -/
def sixB (N : ℕ) : ℕ := 2 ^ 2 ^ (sixS N ^ 4)

/-- Level 4 of Theorem 1(1): `K = 2^{B⁵}`. -/
def sixK (N : ℕ) : ℕ := 2 ^ (sixB N ^ 5)

/-- Level 4 of Theorem 1(1): the channel count `n_ch = K²⁰`. -/
def sixNch (N : ℕ) : ℕ := sixK N ^ 20

/-- Level 4 of Theorem 1(1): `X = n_ch · B`. -/
def sixX (N : ℕ) : ℕ := sixNch N * sixB N

/-- Theorem 1(3): `L = 2^{s³}`. -/
def fiveL (N : ℕ) : ℕ := 2 ^ (sixS N ^ 3)

/-- Theorem 1(3): `B = 2^{s¹⁴}`. -/
def fiveB (N : ℕ) : ℕ := 2 ^ (sixS N ^ 14)

/-- Theorem 1(3): `K = 2^{B⁵}` with the bridge value of `B`. -/
def fiveK (N : ℕ) : ℕ := 2 ^ (fiveB N ^ 5)

/-- Theorem 1(3): `X = n_ch · B = K²⁰ · B` with the bridge values. -/
def fiveX (N : ℕ) : ℕ := fiveK N ^ 20 * fiveB N

/-- The conclusion of the paper's comparison step (its rerun of [V, Appendix A] at the new scale,
paper §2) at top parameter `X` and `N = n + 2`: for coprime positive integers `a + b = c` with
`H = log c > 2^{X³}`, one has `R = log rad(abc) ≥ (1 - 1/N) H`. Not a cited theorem; not
formalized here. -/
def ComparisonConclusion (N X : ℕ) : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
    (2 : ℝ) ^ (X ^ 3) < Real.log c →
      (1 - 1 / (N : ℝ)) * Real.log c ≤ Real.log (rad (a * b * c))

/-- Lemma B.1, eq. (B.2): `c_j = [x^j]((1 - x)^ρ ∑_{d=1}^{p-1} x^d/d)` in `𝔽_p[x]`. -/
noncomputable def lemB1Coeff (p ρ j : ℕ) : ZMod p :=
  (((1 : Polynomial (ZMod p)) - Polynomial.X) ^ ρ *
    ∑ d ∈ Finset.Ico 1 p, Polynomial.C ((d : ZMod p)⁻¹) * Polynomial.X ^ d).coeff j

end SixExp
