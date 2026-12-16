-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SixExp.Defs.Basic
public import SixExp.Proofs.Endgame
public import SixExp.Proofs.Confluent
public import SixExp.Proofs.Carry
public import SixExp.Proofs.Window
public import SixExp.Proofs.Harmonic
public import SixExp.Proofs.Walls
public import SixExp.Proofs.LemmaB1
public import SixExp.Proofs.Discrete
public import SixExp.Proofs.Extraction
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.LinearAlgebra.Span.Basic

/-!
# Statements

One theorem per formalized claim of *Six-Exponential Effective abc Scale Slashed by Ten Orders of
Magnitude*. Each docstring names the claim of the paper.

Scope. The paper's comparison step (its rerun of [V, Appendix A] at the new scale, on top of
[W, V, ACH]) is not formalized. Its conclusion enters the last step of Theorems 1(1) and 1(3)
(`thm1_1_from_comparison`, `thm1_3_from_comparison`) as the explicit hypothesis
`ComparisonConclusion` (definition in `SixExp.Defs.Basic`). The paper's own arithmetic is proved:
the fourth-moment tail bound with the constant `392`, the good-event and counting margins, the
parameter inequalities and the tower comparisons of Theorem 1, the window degree bounds of
Theorem 2(1), and selected algebraic and counting steps of Theorems 2–6 and Lemma B.1.
-/

@[expose] public section

namespace SixExp

open Real Finset

/-! ## Theorem 1(1): the fourth-moment tail and the counting margin (§2) -/

/-- Theorem 1(1), eq. (2.3): the numerical constant
`0.15⁻³ + 2·0.15⁻² + 2·0.75⁻² + 2·0.75⁻¹ < 392`. -/
theorem thm1_tail_constant :
    (20 / 3 : ℝ) ^ 3 + 2 * (20 / 3) ^ 2 + 2 * (4 / 3) ^ 2 + 2 * (4 / 3) < 392 :=
  thm1_tail_constant_proof

/-- Theorem 1(1), eq. (2.3): on a finite grid `s` with nonnegative deviations `x, y` whose fourth
moments are at most `Δ⁴`, the two exceptional counts with their exact support indicators
(`x ≥ 0.15ε` and `x ≥ 0.75ε`) satisfy `E[…] ≤ 392 Δ⁴ / ε²`. -/
theorem thm1_tail_392 {ι : Type*} (s : Finset ι) (x y : ι → ℝ) {ε Δ : ℝ}
    (hε : 0 < ε) (hx : ∀ i ∈ s, 0 ≤ x i) (hy : ∀ i ∈ s, 0 ≤ y i)
    (mx : ∑ i ∈ s, (x i) ^ 4 ≤ s.card * Δ ^ 4) (my : ∑ i ∈ s, (y i) ^ 4 ≤ s.card * Δ ^ 4) :
    ε ^ 2 * (∑ i ∈ s, ((if 3 / 20 * ε ≤ x i then x i * (ε + x i + y i) else 0) +
      (if 3 / 4 * ε ≤ x i then (2 * (x i) ^ 2 / ε) * (ε + y i) else 0))) ≤
      392 * s.card * Δ ^ 4 :=
  thm1_tail_392_proof s x y hε hx hy mx my

/-- Theorem 1(1), the Markov step before (2.2): if `‖x‖₄, ‖y‖₄ ≤ Δ ≤ ε/40` on a finite grid, then
the event `{x ≤ 0.06ε and y ≤ 0.06ε}` has grid probability at least `1 - 2(5/12)⁴`. -/
theorem thm1_markov_event {ι : Type*} (s : Finset ι) (x y : ι → ℝ) {ε Δ : ℝ}
    (hε : 0 < ε) (hΔ : 0 ≤ Δ) (hr : Δ ≤ ε / 40)
    (mx : ∑ i ∈ s, (x i) ^ 4 ≤ s.card * Δ ^ 4) (my : ∑ i ∈ s, (y i) ^ 4 ≤ s.card * Δ ^ 4) :
    (1 - 2 * (5 / 12 : ℝ) ^ 4) * s.card ≤
      ((s.filter fun i ↦ x i ≤ 3 / 50 * ε ∧ y i ≤ 3 / 50 * ε).card : ℝ) :=
  thm1_markov_event_proof s x y hε hΔ hr mx my

/-- Theorem 1(1), eq. (2.2) and the line before it: the remaining degree fraction
`1 - 2(ν + 0.06ε) = 0.08ε` for `ν = 1/2 - ε/10`, and `(1 - 2(5/12)⁴)·0.04² > 0.0014`. -/
theorem thm1_candidate_constant :
    (∀ ε : ℝ, 1 - 2 * ((1 / 2 - ε / 10) + 6 / 100 * ε) = 8 / 100 * ε) ∧
      (14 / 10000 : ℝ) < (1 - 2 * (5 / 12) ^ 4) * (4 / 100) ^ 2 :=
  thm1_candidate_constant_proof

/-- Theorem 1(1), the display after (2.3): `3·392/40⁴ < 0.00046 < 0.0014`. -/
theorem thm1_total_cost_constant :
    (3 * 392 / 40 ^ 4 : ℝ) < 46 / 100000 ∧ (46 / 100000 : ℝ) < 14 / 10000 :=
  thm1_total_cost_constant_proof

/-- Theorem 1(1), the display after (2.3): on a nonempty finite grid with `‖x‖₄, ‖y‖₄ ≤ Δ ≤ ε/40`,
three times the exceptional count of (2.3) is strictly below the candidate count
`#{x ≤ 0.06ε, y ≤ 0.06ε} · (0.04ε)²`. (This is the numerical comparison only; the existence of
the common auxiliary polynomial from it is the linear algebra of [W], not formalized here.) -/
theorem thm1_three_system_surplus {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (x y : ι → ℝ)
    {ε Δ : ℝ} (hε : 0 < ε) (hΔ : 0 ≤ Δ) (hr : Δ ≤ ε / 40)
    (hx : ∀ i ∈ s, 0 ≤ x i) (hy : ∀ i ∈ s, 0 ≤ y i)
    (mx : ∑ i ∈ s, (x i) ^ 4 ≤ s.card * Δ ^ 4) (my : ∑ i ∈ s, (y i) ^ 4 ≤ s.card * Δ ^ 4) :
    3 * (∑ i ∈ s, ((if 3 / 20 * ε ≤ x i then x i * (ε + x i + y i) else 0) +
      (if 3 / 4 * ε ≤ x i then (2 * (x i) ^ 2 / ε) * (ε + y i) else 0))) <
      ((s.filter fun i ↦ x i ≤ 3 / 50 * ε ∧ y i ≤ 3 / 50 * ε).card : ℝ) * (ε / 25) ^ 2 :=
  thm1_three_system_surplus_proof s hs x y hε hΔ hr hx hy mx my

/-- Theorem 1(1), eq. (2.1): with `h = ∑_{j=1}^{s-1} 1/j`, `s = 2^{15000N}`, `ε = 1/(64N)` and
`N ≥ 2`, the fourth-moment scale `Δ = 4/h` satisfies `Δ < ε/40`. -/
theorem thm1_delta_ratio {N : ℕ} (hN : 2 ≤ N) :
    4 / (harmonic (sixS N - 1) : ℝ) < (1 / (64 * (N : ℝ))) / 40 :=
  thm1_delta_ratio_proof hN

/-! ## Theorem 1(1): the parameter inequalities and the tower (§2, steps (1)–(4)) -/

/-- Theorem 1(1), step (1): with `E = 64N`, `ε = 1/E`, `s = 2^{15000N}`, `A = s⁶` and `N ≥ 2`:
`20/E + 3/A < 1/(2N)`, `(2E + s)(4s + 1) < εA`, and `ε ≤ 1/128`. -/
theorem thm1_step1 {N : ℕ} (hN : 2 ≤ N) :
    20 / (64 * (N : ℝ)) + 3 / (sixA N : ℝ) < 1 / (2 * (N : ℝ)) ∧
      (2 * (64 * N) + sixS N) * (4 * sixS N + 1) < (1 / (64 * (N : ℝ))) * (sixA N : ℝ) ∧
      1 / (64 * (N : ℝ)) ≤ 1 / 128 :=
  thm1_step1_proof hN

/-- Theorem 1(1), step (2): `D_max = (4A)^{2^{2s}}` satisfies `2s(D_max + 2) < L`, and
`L > 12E²A`, `4L⁻⁸ < 1/(2E)`, `K > L¹⁰⁰⁰` (with `E = 64N`, `N ≥ 2`). -/
theorem thm1_step2 {N : ℕ} (hN : 2 ≤ N) :
    2 * sixS N * ((4 * sixA N) ^ 2 ^ (2 * sixS N) + 2) < sixL N ∧
      12 * (64 * N) ^ 2 * sixA N < sixL N ∧
      4 / (sixL N : ℝ) ^ 8 < 1 / (2 * (64 * (N : ℝ))) ∧
      sixL N ^ 1000 < sixK N :=
  thm1_step2_proof hN

/-- Theorem 1(1), step (3): `3s³2^s`, `4s²` and `W₀ = C(s+2,3) ≤ s³` lie below `L`;
`2^{s⁴} > 1000 s¹⁰ 2^{s²}`; `B > M_thr¹⁰⁰⁰` for `M_thr = L^{s¹⁰}`; and `2^{6E} s < L`. -/
theorem thm1_step3 {N : ℕ} (hN : 2 ≤ N) :
    3 * sixS N ^ 3 * 2 ^ sixS N < sixL N ∧ 4 * sixS N ^ 2 < sixL N ∧
      (sixS N + 2).choose 3 ≤ sixS N ^ 3 ∧ sixS N ^ 3 < sixL N ∧
      1000 * sixS N ^ 10 * 2 ^ (sixS N ^ 2) < 2 ^ (sixS N ^ 4) ∧
      (sixL N ^ (sixS N ^ 10)) ^ 1000 < sixB N ∧
      2 ^ (6 * (64 * N)) * sixS N < sixL N :=
  thm1_step3_proof hN

/-- Theorem 1(1), step (4), with `z = 65536N`: `s⁴ + 3 < T₁(z)`, `B⁶ < 2^{2^{s⁴+3}} < T₃(z)`,
`X³ = B³K⁶⁰ < 2^{B⁶} < T₄(z)`, and `2^{X³} ≤ T₅(z)/2 < log T₆(z)`. -/
theorem thm1_step4 {N : ℕ} (hN : 2 ≤ N) :
    sixS N ^ 4 + 3 < T 1 (65536 * N) ∧
      sixB N ^ 6 < 2 ^ 2 ^ (sixS N ^ 4 + 3) ∧ 2 ^ 2 ^ (sixS N ^ 4 + 3) < T 3 (65536 * N) ∧
      sixX N ^ 3 = sixB N ^ 3 * sixK N ^ 60 ∧
      sixX N ^ 3 < 2 ^ (sixB N ^ 6) ∧ 2 ^ (sixB N ^ 6) < T 4 (65536 * N) ∧
      2 * 2 ^ (sixX N ^ 3) ≤ T 5 (65536 * N) ∧
      (T 5 (65536 * N) : ℝ) / 2 < Real.log (T 6 (65536 * N)) :=
  thm1_step4_proof hN

/-- §1.2: for positive reals `c` and `r`, with `η = 1/(n+1)` and `N = n + 2`, the radical bound
`c ≤ r^{1+η}` holds if and only if `log r ≥ (1 - 1/N) log c`; in particular, whenever it fails,
`R < (1 - 1/N) H`. -/
theorem sec1_radical_criterion (n : ℕ) {c r : ℝ} (hc : 0 < c) (hr : 0 < r) :
    c ≤ r ^ (1 + 1 / ((n : ℝ) + 1)) ↔
      (1 - 1 / ((n : ℝ) + 2)) * Real.log c ≤ Real.log r :=
  sec1_radical_criterion_proof n hc hr

/-- Theorem 1(1), the last step of its proof: the paper's comparison step at `s = 2^{15000N}`
(`ComparisonConclusion`, not formalized here) together with the tower comparison gives eq. (1.1):
for coprime positive integers `a + b = c` and `n ≥ 0`,
`c ≤ max{T₆(65536(n+2)), rad(abc)^{1+1/(n+1)}}`. -/
theorem thm1_1_from_comparison (n : ℕ) (hcomp : ComparisonConclusion (n + 2) (sixX (n + 2)))
    (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (habc : a + b = c) (hcop : Nat.Coprime a b) :
    (c : ℝ) ≤ max (T 6 (65536 * (n + 2)) : ℝ)
      ((rad (a * b * c) : ℝ) ^ (1 + 1 / ((n : ℝ) + 1))) :=
  thm1_1_from_comparison_proof n hcomp a b c ha hb habc hcop

/-! ## Theorem 1(3): the five-level bridge -/

/-- Theorem 1(3), the checks in its proof, with `L = 2^{s³}`, `B = 2^{s¹⁴}`, `E = 64N`, `N ≥ 2`
and `z = 262144N`: `s¹⁴ > 1000 s¹³`, `B > M_thr¹⁰⁰⁰` for `M_thr = L^{s¹⁰}`, `3s³2^s < L`,
`2^{6E}s < L`, `L > 12E²A`, `L⁸ > 8E`, `K > L¹⁰⁰⁰`, and `6s¹⁴ < T₁(z)`, `B⁶ < T₂(z)`,
`X³ < T₃(z)`, `2^{X³} < log T₅(z)`. -/
theorem thm1_3_checks {N : ℕ} (hN : 2 ≤ N) :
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
      (2 : ℝ) ^ (fiveX N ^ 3) < Real.log (T 5 (262144 * N)) :=
  thm1_3_checks_proof hN

/-- Theorem 1(3), the last step of its proof: the paper's comparison step in the bridge setting
(`ComparisonConclusion` at the bridge value of `X`, under the degree hypotheses of Theorem 1(3);
not formalized here) together with the tower comparison gives eq. (1.2): for coprime positive
integers `a + b = c` and `n ≥ 0`, `c ≤ max{T₅(262144(n+2)), rad(abc)^{1+1/(n+1)}}`. -/
theorem thm1_3_from_comparison (n : ℕ) (hcomp : ComparisonConclusion (n + 2) (fiveX (n + 2)))
    (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (habc : a + b = c) (hcop : Nat.Coprime a b) :
    (c : ℝ) ≤ max (T 5 (262144 * (n + 2)) : ℝ)
      ((rad (a * b * c) : ℝ) ^ (1 + 1 / ((n : ℝ) + 1))) :=
  thm1_3_from_comparison_proof n hcomp a b c ha hb habc hcop

/-! ## Theorem 2: carry inversion and elimination degrees (§3) -/

/-- §3.1, the line after the carry polynomial: for a prime `p` and `1 ≤ h ≤ p - 1`,
`C(p,h)/p = C(p-1,h-1)/h`, and modulo `p` this is `(-1)^{h-1}/h`. -/
theorem sec3_carry_binomial (p : ℕ) [hp : Fact p.Prime] {h : ℕ} (h1 : 1 ≤ h) (hp1 : h < p) :
    ((p.choose h : ℚ) / p = ((p - 1).choose (h - 1) : ℚ) / h) ∧
      ((p.choose h / p : ℕ) : ZMod p) = (-1 : ZMod p) ^ (h - 1) / (h : ZMod p) :=
  sec3_carry_binomial_proof p h1 hp1

/-- Theorem 2(2), in the matrix form of its proof: over a field of characteristic `p`, for a finite
set `S` of distinct nodes `u = -ρ` with orders `d_u < p`, a chosen node `v ∈ S` and `H < p`, scalars
`c_0, …, c_H` with `∑_k c_k M_{k,(u,j)} = [u = v ∧ j = d_v]` for the confluent matrix
`M_{k,(u,j)} = u^{k-j}/(k-j)!` (`k ≥ j`, else `0`) exist if and only if
`N_tot = ∑_{u ∈ S} (d_u + 1) ≤ H + 1`. The passage from Hasse derivatives to this matrix is not
formalized. -/
theorem thm2_2_matrix_threshold {F : Type*} [Field F] [DecidableEq F] (p : ℕ) [Fact p.Prime] [CharP F p]
    (S : Finset F) (d : F → ℕ) (hd : ∀ u ∈ S, d u < p) (v : F) (hv : v ∈ S)
    (H : ℕ) (hH : H < p) :
    (∃ c : ℕ → F, ∀ u ∈ S, ∀ j ≤ d u,
      (∑ k ∈ range (H + 1), c k *
        (if j ≤ k then u ^ (k - j) / ((k - j).factorial : F) else 0)) =
          if u = v ∧ j = d v then 1 else 0) ↔
      (∑ u ∈ S, (d u + 1)) ≤ H + 1 :=
  thm2_2_matrix_threshold_proof p S d hd v hv H hH

/-- **Theorem 2(2)** (eq. (1.5)): over a field `F` of characteristic `p`, a pure Witt increment of
parameter `T` shifts the penultimate slot `z ↦ z + T` and the last slot `Y ↦ Y + C(z, T)` with
`C(z, T) = -∑_{n=1}^{p-1} (C(p,n)/p) z^{p-n} T^n`; the invariant Hasse derivative `D_k F` is the
coefficient of `T^k`. For `F = ∑_{u ∈ S} ∑_{j ≤ d_u} z^{ρ_u} Y^j G_{u,j}(z^p)` with nodes
`u = -ρ_u`, `d_u < p`, a chosen node `v ∈ S` and `H < p`: scalars `b_0, …, b_H` with
`z^{ρ_v + p d_v} G_{v,d_v}(z^p) = ∑_{k ≤ H} b_k z^k D_k F` for all such `F` and all values `z`,
`Y = y` exist if and only if `N_tot = ∑_{u ∈ S} (d_u + 1) ≤ H + 1`. Over an infinite field such as
`𝔽̄_p` the identity at all points is the polynomial identity (1.5); the paper's `S ⊆ {0, …, p-1}`,
`N_tot ≤ p` and odd `p` are not needed. -/
theorem thm2_2_extraction {F : Type*} [Field F] [DecidableEq F]
    (p : ℕ) [Fact p.Prime] [CharP F p]
    (S : Finset F) (r d : F → ℕ) (hr : ∀ u ∈ S, u = -(r u : F))
    (hd : ∀ u ∈ S, d u < p) (v : F) (hv : v ∈ S) (H : ℕ) (hH : H < p) :
    (∃ b : ℕ → F, ∀ (G : F → ℕ → Polynomial F) (z y : F),
      let Z := Polynomial.C z + Polynomial.X
      let Y := Polynomial.C y + ∑ n ∈ Finset.Ico 1 p,
        Polynomial.C (-((p.choose n / p : ℕ) : F) * z ^ (p - n)) * Polynomial.X ^ n
      let shifted := ∑ u ∈ S, ∑ j ∈ Finset.range (d u + 1),
        Z ^ (r u) * Y ^ j * (G u j).comp (Z ^ p)
      z ^ (r v + p * d v) * (G v (d v)).eval (z ^ p) =
        ∑ k ∈ Finset.range (H + 1), b k * z ^ k * shifted.coeff k) ↔
      (∑ u ∈ S, (d u + 1)) ≤ H + 1 :=
  thm2_2_extraction_proof p S r d hr hd v hv H hH

/-- Theorem 2(1), the product bound (3.3): if each exceptional step multiplies the degree ceiling by
the Wronskian size, `b_{k+1} = b_k (d_k + 1)` with `d_k ≤ b_k` and `b₀ = a ≥ 1`, then the product
`C` of the Wronskian sizes after `g` steps satisfies `C ≤ (2a)^{2^g} = U`. -/
theorem thm2_1_wronskian_product {a g : ℕ} (ha : 1 ≤ a) (b d : ℕ → ℕ) (hb0 : b 0 = a)
    (hstep : ∀ k, b (k + 1) = b k * (d k + 1)) (hd : ∀ k, d k ≤ b k) :
    ∏ k ∈ range g, (d k + 1) ≤ (2 * a) ^ 2 ^ g :=
  thm2_1_wronskian_product_proof ha b d hb0 hstep hd

/-- Theorem 2(1), last sentence: at `m = 2`, `a = 2s⁶`, `g ≤ 2⌊log₂ s⌋` and `s = 2^{15000N}`,
both normalized degrees of (1.4) lie strictly below `2^{s³}`: `U = (2a)^{2^g} < 2^{s³}` and
`m(s-1)(U+1) < 2^{s³}`. -/
theorem thm2_1_window_degrees {N g : ℕ} (hN : 2 ≤ N) (hg : g ≤ 2 * Nat.log 2 (sixS N)) :
    (2 * (2 * sixS N ^ 6)) ^ 2 ^ g < 2 ^ (sixS N ^ 3) ∧
      2 * (sixS N - 1) * ((2 * (2 * sixS N ^ 6)) ^ 2 ^ g + 1) < 2 ^ (sixS N ^ 3) :=
  thm2_1_window_degrees_proof hN hg

/-- Theorem 2(3), the loss bookkeeping in its proof: if each exceptional step at most doubles the
normalized loss and adds `c ≥ 0`, and each other step adds at most `c`, then after `n` steps, with
`e` exceptional and `m` other steps, the loss is at most `2^e (ℓ₀ + c(m+1))`. -/
theorem thm2_3_loss_amplification (n : ℕ) (kind : ℕ → Bool) (ℓ : ℕ → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (h0 : 0 ≤ ℓ 0)
    (hstep : ∀ i < n, ℓ (i + 1) ≤ (if kind i then 2 else 1) * ℓ i + c) :
    ℓ n ≤ 2 ^ ((range n).filter fun i ↦ kind i = true).card *
      (ℓ 0 + c * (((range n).filter fun i ↦ kind i = false).card + 1)) :=
  thm2_3_loss_amplification_proof n kind ℓ hc h0 hstep

/-- Theorem 2(3), consequences of (1.6): `1/2 ≤ 2^{k+1}(εA + 2s)/b₀` gives
`2^k ≥ b₀/(4(εA + 2s))` (so `k ≥ log₂(b₀/(4(εA+2s)))`), and at `k = 0` it forces
`b₀ ≤ 4(εA + 2s)`; at the scales of Theorem 1, `b₀ = (1 + ε/2)A > 4(εA + 2s)`. -/
theorem thm2_3_consequences :
    (∀ (k : ℕ) {ε A s b₀ : ℝ}, 0 < b₀ → 0 < ε * A + 2 * s →
        1 / 2 ≤ 2 ^ (k + 1) * (ε * A + 2 * s) / b₀ →
        b₀ / (4 * (ε * A + 2 * s)) ≤ 2 ^ k) ∧
      (∀ {N : ℕ}, 2 ≤ N →
        4 * ((1 / (64 * (N : ℝ))) * sixA N + 2 * sixS N) <
          (1 + (1 / (64 * (N : ℝ))) / 2) * sixA N) :=
  thm2_3_consequences_proof

/-! ## Theorem 3: harmonic fluctuations (§4) -/

/-- Theorem 3(1), the energy step: if `w_{i+j} ≥ w_i + w_j` whenever `i, j ≥ 1` and `i + j < s`,
then `w_j ≥ j w₁` for `1 ≤ j < s`, so the transfer `(x₁, x_j) ↦ (x₁ + jt, x_j - t)` changes the
energy by `(j w₁ - w_j) t ≤ 0` for `t ≥ 0`. -/
theorem thm3_1_superadditive (s : ℕ) (w : ℕ → ℝ)
    (hw : ∀ i j, 1 ≤ i → 1 ≤ j → i + j < s → w i + w j ≤ w (i + j))
    {j : ℕ} (hj : 1 ≤ j) (hjs : j < s) :
    (j : ℝ) * w 1 ≤ w j ∧ ∀ t : ℝ, 0 ≤ t → ((j : ℝ) * w 1 - w j) * t ≤ 0 :=
  thm3_1_superadditive_proved s w hw hj hjs

/-- Theorem 3(2), the last step of its proof: a discrete uniform variable on `{0, …, M-1}`
(`M ≥ 1`) has mean `(M-1)/2` and variance `(M²-1)/12 ≥ (mean)²/3`. -/
theorem thm3_uniform_variance {M : ℕ} (hM : 1 ≤ M) :
    (∑ i ∈ range M, (i : ℝ)) / M = ((M : ℝ) - 1) / 2 ∧
      (∑ i ∈ range M, ((i : ℝ) - ((M : ℝ) - 1) / 2) ^ 2) / M = ((M : ℝ) ^ 2 - 1) / 12 ∧
      (((M : ℝ) - 1) / 2) ^ 2 / 3 ≤ ((M : ℝ) ^ 2 - 1) / 12 :=
  thm3_uniform_variance_proved hM

/-- Theorem 3(2), the digit step of its proof: for `K ≥ 2` and base `p ≥ 2`, let `t + 1` be the
leading base-`p` digit of `K` times its place value. Then `t ≤ K`, `t + 1 ≥ (K+1)/2`, `t ≥ K/4`,
and every `r ≤ t` is digitwise at most `t`. -/
theorem thm3_2_leading_digit {p K : ℕ} (hp : 2 ≤ p) (hK : 2 ≤ K) :
    K / p ^ Nat.log p K * p ^ Nat.log p K - 1 ≤ K ∧
      K + 1 ≤ 2 * (K / p ^ Nat.log p K * p ^ Nat.log p K) ∧
      K ≤ 4 * (K / p ^ Nat.log p K * p ^ Nat.log p K - 1) ∧
      ∀ r ≤ K / p ^ Nat.log p K * p ^ Nat.log p K - 1, ∀ i : ℕ,
        r / p ^ i % p ≤ (K / p ^ Nat.log p K * p ^ Nat.log p K - 1) / p ^ i % p :=
  thm3_2_leading_digit_proved hp hK

/-- Theorem 3(2), the fiber bound of its proof (case `K ≥ 2`): if the fibers `{0, …, n_k - 1}`
(`0 ≤ k ≤ K`) have `n_k ≥ 1` and `n_r ≥ 1 + C(t - r)` for `r ≤ t`, where `t ≤ K`,
`t + 1 ≥ (K+1)/2` and `t ≥ K/4`, then the mean of the first coordinate is at least `C K/32`. -/
theorem thm3_2_fiber_mean {K t : ℕ} {C : ℝ} (hC : 0 ≤ C) (n : ℕ → ℕ)
    (hn : ∀ k ≤ K, 1 ≤ n k) (hnt : ∀ r ≤ t, 1 + C * ((t : ℝ) - r) ≤ n r)
    (htK : t ≤ K) (ht1 : K + 1 ≤ 2 * (t + 1)) (ht4 : K ≤ 4 * t) :
    C * K / 32 ≤ (∑ k ∈ range (K + 1), ∑ i ∈ range (n k), (i : ℝ)) /
      (∑ k ∈ range (K + 1), (n k : ℝ)) :=
  thm3_2_fiber_mean_proved hC n hn hnt htK ht1 ht4

/-- Theorem 3(2), the fiber bound of its proof (case `K = 1`): if `n₀ ≥ 1 + C` and `n₁ ≥ 1`, the
mean of the first coordinate is at least `C/4`. -/
theorem thm3_2_fiber_mean_one {C : ℝ} (hC : 0 ≤ C) (n : ℕ → ℕ)
    (h0 : 1 + C ≤ n 0) (h1 : 1 ≤ n 1) :
    C / 4 ≤ (∑ k ∈ range 2, ∑ i ∈ range (n k), (i : ℝ)) / (∑ k ∈ range 2, (n k : ℝ)) :=
  thm3_2_fiber_mean_one_proved hC n h0 h1

/-- **Theorem 3(2)** (eq. (1.9)): let `G` be a nonempty finite grid of exponent tuples
`(a, I_{X,1}, …, I_{X,m'})` (`a` collects any extra coordinates) that is downward closed in the
`X`-exponents and admits transfer from exponent `k` in slot `j ≥ 2` to any `r` whose base-`p` digits
are at most those of `k`, adding `C_j (k - r)` to slot `1` with `C_j = j p^{j-1}`. With
`x_i = p^i I_{X,i}/D₀`, `Z = ∑ x_i` and `h = ∑_{i=1}^{m'} 1/i`, under the uniform probability on
`G`, for every real `ν`: `‖Z - ν‖₄ ≥ sd(Z) ≥ E[Z]/(32√3 h)`, uniformly in `p ≥ 2`.
(Lean indexes slot `i + 1` by `i : Fin m'`.) -/
theorem thm3_2_discrete {α : Type*} [DecidableEq α] {m' p : ℕ} (hp : 2 ≤ p) {D₀ : ℝ}
    (hD : 0 < D₀) (G : Finset (α × (Fin m' → ℕ))) (hG : G.Nonempty)
    (hdown : ∀ g ∈ G, ∀ e : Fin m' → ℕ, e ≤ g.2 → (g.1, e) ∈ G)
    (htransfer : ∀ g ∈ G, ∀ i₀ j : Fin m', (i₀ : ℕ) = 0 → 1 ≤ (j : ℕ) → ∀ r : ℕ,
      (∀ k : ℕ, r / p ^ k % p ≤ g.2 j / p ^ k % p) →
      (g.1, Function.update (Function.update g.2 j r) i₀
        (g.2 i₀ + ((j : ℕ) + 1) * p ^ (j : ℕ) * (g.2 j - r))) ∈ G)
    (ν : ℝ) :
    let Z : α × (Fin m' → ℕ) → ℝ := fun g ↦ ∑ i : Fin m', (p : ℝ) ^ ((i : ℕ) + 1) * g.2 i / D₀
    let μ : ℝ := (∑ g ∈ G, Z g) / G.card
    let sd : ℝ := Real.sqrt ((∑ g ∈ G, (Z g - μ) ^ 2) / G.card)
    let h : ℝ := ∑ i ∈ Icc 1 m', (1 : ℝ) / i
    sd ≤ ((∑ g ∈ G, (Z g - ν) ^ 4) / G.card) ^ (1 / 4 : ℝ) ∧ μ / (32 * Real.sqrt 3 * h) ≤ sd :=
  thm3_2_discrete_proof hp hD G hG hdown htransfer ν

/-! ## Theorem 4: endpoint-rank and position-wire walls (Appendix A) -/

/-- Theorem 4(1), the norm product in its proof: for `t ≥ 0`, `M ≥ 1` and `Y ≥ (16M)⁸`,
`2^{4t} M^{7t/6} Y^{-5t/6} ≤ Y^{-t/2}`. -/
theorem thm4_1_norm_product {t M Y : ℝ} (ht : 0 ≤ t) (hM : 1 ≤ M) (hY : (16 * M) ^ (8 : ℝ) ≤ Y) :
    (2 : ℝ) ^ (4 * t) * M ^ (7 * t / 6) * Y ^ (-(5 * t / 6)) ≤ Y ^ (-(t / 2)) :=
  thm4_1_norm_product_proved ht hM hY

/-- Theorem 4(1), the telescoping count in its proof: for `0 < α ≤ 1/6`,
`k₀ = ⌊1/(6α)⌋ ≥ 1/(12α)` and `3α k₀ ≤ 1/2`. -/
theorem thm4_1_telescoping {α : ℝ} (hα : 0 < α) (hα6 : α ≤ 1 / 6) :
    1 / (12 * α) ≤ (⌊1 / (6 * α)⌋ : ℝ) ∧ 3 * α * (⌊1 / (6 * α)⌋ : ℝ) ≤ 1 / 2 :=
  thm4_1_telescoping_proved hα hα6

/-- Theorem 4(1), eq. (1.11) from Hadamard's bound: if
`1 ≤ (D e^{h})^{Dd} Y^{-tDd/4}` with `D, d > 0`, `Y > 1`, and `t ≥ q/(6α)` (`q ≥ 0`, `α > 0`), then
`h + log D ≥ q log Y/(24α)`. -/
theorem thm4_1_height_wall {D d Y h t q α : ℝ} (hD : 0 < D) (hd : 0 < d) (hY : 1 < Y)
    (hα : 0 < α) (hq : 0 ≤ q) (ht : q / (6 * α) ≤ t)
    (hdet : 1 ≤ (D * Real.exp h) ^ (D * d) * Y ^ (-(t * D * d / 4))) :
    q * Real.log Y / (24 * α) ≤ h + Real.log D :=
  thm4_1_height_wall_proved hD hd hY hα hq ht hdet

/-- Theorem 4(2), eq. (1.12) forces `m > 2ⁿ`: if `0 < e_gap < s_A`, `d_V ≥ 2b > 0`, `m ≥ 1` and
`e_gap log m > s_A n log(d_V/b)`, then `m > 2ⁿ`. -/
theorem thm4_2_wire_gap (n : ℕ) {egap sA m dV b : ℝ} (he : 0 < egap) (hes : egap < sA)
    (hb : 0 < b) (hdV : 2 * b ≤ dV) (hm : 1 ≤ m)
    (hgap : sA * n * Real.log (dV / b) < egap * Real.log m) :
    (2 : ℝ) ^ n < m :=
  thm4_2_wire_gap_proved n he hes hb hdV hm hgap

/-- Theorem 4(2), the placewise wall: if `(m-1) h₂(U) < 6 T H_obs` with `h₂(U) ≥ (n/2) log D`,
`D ≥ 2`, `0 ≤ T ≤ 2 H_obs` and `m ≥ 1`, then `H_obs² > (m-1) n log D / 24`. -/
theorem thm4_2_placewise (n : ℕ) {m h₂ T H D : ℝ} (hm : 1 ≤ m) (hD : 2 ≤ D) (hH : 0 ≤ H)
    (hT0 : 0 ≤ T) (hT : T ≤ 2 * H) (hh : ((n : ℝ) / 2) * Real.log D ≤ h₂)
    (hneg : (m - 1) * h₂ < 6 * T * H) :
    (m - 1) * n * Real.log D / 24 < H ^ 2 :=
  thm4_2_placewise_proved n hm hD hH hT0 hT hh hneg

/-- Theorem 4(2): `H_obs² > (m-1) n log D/24` with `m > 2ⁿ`, `D ≥ 2` and `n ≥ 24` gives
`H_obs ≥ 2^{n/3}`. -/
theorem thm4_2_two_pow {n m : ℕ} {H D : ℝ} (hn : 24 ≤ n) (hm : 2 ^ n < m) (hD : 2 ≤ D)
    (hH : 0 ≤ H) (hwall : ((m : ℝ) - 1) * n * Real.log D / 24 < H ^ 2) :
    (2 : ℝ) ^ ((n : ℝ) / 3) ≤ H :=
  thm4_2_two_pow_proved hn hm hD hH hwall

/-- Theorem 4(2), eq. (1.13): if `(m-1) h₂(U) < 6 T H_obs` with `h₂(U) ≥ ρ T log 2/3`, `T > 0`,
`ρ > 0` and `m ≥ 1`, then `H_obs > (m-1) ρ log 2/18`. -/
theorem thm4_2_taylor_wall {m h₂ T H ρ : ℝ} (hm : 1 ≤ m) (hT : 0 < T) (hρ : 0 < ρ)
    (hh : ρ * T * Real.log 2 / 3 ≤ h₂) (hneg : (m - 1) * h₂ < 6 * T * H) :
    (m - 1) * ρ * Real.log 2 / 18 < H :=
  thm4_2_taylor_wall_proved hm hT hρ hh hneg

/-! ## Theorem 5: probe-only separators (§5) -/

/-- Theorem 5, the last step of its proof: over a field, a linear map `L` with `L S₁ = I` and
`L Dᵢ = 0` for every helper `i` exists if and only if `S₁` is injective and `im S₁` meets the sum
of all helper images trivially. -/
theorem thm5_probe_separator_iff {K U V : Type*} [Field K] [AddCommGroup U] [Module K U]
    [AddCommGroup V] [Module K V] {ι : Type*} {W : ι → Type*} [∀ i, AddCommGroup (W i)]
    [∀ i, Module K (W i)] (S₁ : U →ₗ[K] V) (D : ∀ i, W i →ₗ[K] V) :
    (∃ L : V →ₗ[K] U, L ∘ₗ S₁ = LinearMap.id ∧ ∀ i, L ∘ₗ D i = 0) ↔
      Function.Injective S₁ ∧ Disjoint (LinearMap.range S₁) (⨆ i, LinearMap.range (D i)) :=
  thm5_probe_separator_iff_proved S₁ D

/-! ## Theorem 6 and Lemma B.1: forbidden-position surplus (Appendix B) -/

/-- Lemma B.1, first case in its proof: over a field, if `x - r ≠ 0` for `0 ≤ r ≤ ρ`, then
`∑_{r=0}^{ρ} (-1)^r C(ρ,r)/(x - r) = (-1)^ρ ρ! / (x(x-1)⋯(x-ρ))`. -/
theorem lemB1_partial_fraction {F : Type*} [Field F] (ρ : ℕ) (x : F)
    (hx : ∀ r ≤ ρ, x - r ≠ 0) :
    ∑ r ∈ range (ρ + 1), (-1 : F) ^ r * (ρ.choose r : F) / (x - r) =
      (-1) ^ ρ * (ρ.factorial : F) / ∏ r ∈ range (ρ + 1), (x - r) :=
  lemB1_partial_fraction_proved ρ x hx

/-- Lemma B.1, second case in its proof: over a field in which `1, …, ρ` are nonzero, for `1 ≤ j ≤ ρ`,
`∑_{r=0}^{j-1} (-1)^r C(ρ,r)/(j - r) = (-1)^{j+1} C(ρ,j) ∑_{r=ρ-j+1}^{ρ} 1/r`. -/
theorem lemB1_low_identity {F : Type*} [Field F] {ρ j : ℕ} (hj : 1 ≤ j) (hjρ : j ≤ ρ)
    (hF : ∀ r : ℕ, 1 ≤ r → r ≤ ρ → (r : F) ≠ 0) :
    ∑ r ∈ range j, (-1 : F) ^ r * (ρ.choose r : F) / ((j : F) - r) =
      (-1) ^ (j + 1) * (ρ.choose j : F) * ∑ r ∈ Icc (ρ - j + 1) ρ, 1 / (r : F) :=
  lemB1_low_identity_proved hj hjρ hF

/-- Lemma B.1, the count in its proof: for a prime `p` and `ρ < p`, at least `(p-1)/2` indices
`j ∈ {1, …, p-1}` have `c_j ≠ 0` in `𝔽_p`. -/
theorem lemB1_count (p : ℕ) [Fact p.Prime] {ρ : ℕ} (hρ : ρ < p) :
    p - 1 ≤ 2 * ((Icc 1 (p - 1)).filter fun j ↦ lemB1Coeff p ρ j ≠ 0).card :=
  lemB1_count_proved p hρ

/-- Lemma B.1, the coefficient-pair count after the Witt reduction (the count the lemma states, for
the coefficients `c_j - a c_{p+j}` of its proof): for a prime `p`, `ρ < p` and `2 ≤ B_pair < p`,
at least `B_pair (p-1)/4` pairs `(a, j) ∈ [1, B_pair] × {1, …, p-1}` give `c_j - a c_{p+j} ≠ 0`
modulo `p`. The reduction from the Witt carry to this coefficient is not formalized. -/
theorem lemB1_pairs (p : ℕ) [Fact p.Prime] {ρ B : ℕ} (hρ : ρ < p) (hB : 2 ≤ B) (hBp : B < p) :
    B * (p - 1) ≤ 4 * ((Icc 1 B ×ˢ Icc 1 (p - 1)).filter fun aj : ℕ × ℕ ↦
      lemB1Coeff p ρ aj.2 - (aj.1 : ZMod p) * lemB1Coeff p ρ (p + aj.2) ≠ 0).card :=
  lemB1_pairs_proved p hρ hB hBp

/-- Theorem 6, the pair count in its proof: at `s = 2^{15000 N₀}` (`N₀ ≥ 2`) with at most
`g ≤ 2⌊log₂ s⌋` exceptional slots, the `s/2 - 1` even slots `i ∈ {2, …, s-2}` leave
`s/2 - 1 - g ≥ 0.48 s` disjoint adjacent pairs. -/
theorem thm6_pair_count {N₀ g : ℕ} (hN : 2 ≤ N₀) (hg : g ≤ 2 * Nat.log 2 (sixS N₀)) :
    (48 / 100 : ℝ) * sixS N₀ ≤ (sixS N₀ : ℝ) / 2 - 1 - g :=
  thm6_pair_count_proof hN hg

/-- Theorem 6, eq. (1.16), the numerical inequality of the final count (not the forbidden-position
injection, which is not formalized): at `s = 2^{15000 N₀}` (`N₀ ≥ 2`), `A = s⁶`,
`h = ∑_{j=1}^{s-1} 1/j` and `B_pair = ⌊A/(1000hs)⌋`: `B_pair ≥ s^{4.9}`, `s⁵/5 ≥ s^{4.99}`,
`2A + 1 ≤ s^{6.01}`, `4.9(2s-4) + 4.99·0.48s = 12.1952s - 19.6 > 12.02s`, and for every
`b ≥ 0.48s`, `B_pair^{2s-4} (s⁵/5)^b > (2A + 1)^{2s}`. -/
theorem thm6_surplus {N₀ : ℕ} (hN : 2 ≤ N₀) :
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
              (2 * sixS N₀ - 4) * ((sixS N₀ : ℝ) ^ 5 / 5) ^ b :=
  thm6_surplus_proof hN

/-- Theorem 6, the window checks in its proof, with `ε = 1/(64N₀)`, `ν = 1/2 - ε/10`, `s`, `A`,
`h` and `B = B_pair` as above: `B + 1 ≤ 2A/(1000hs)`, `h ≥ log s ≥ 150/ε`,
`s(B+1)/(2A) ≤ 1/(1000h) < 0.06ε`, the two-vector degree `2(2Aν + s(B+1)) ≤ 2A`, the energy
`4Aν + 2 + 2s²(B+1) < 2A(2s-1)ν/h` (in units of `P`), `2Aν - 1 ≥ (1 - ε/2)A`,
`2s(B+1) + 2 < (1 - ε/2)A`, and `(e-1)(2Aν - 1) ≥ ((e-1) - 2εe)A` for `e ≥ 1`. -/
theorem thm6_window_checks {N₀ : ℕ} (hN : 2 ≤ N₀) :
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
      ∀ e : ℝ, 1 ≤ e → ((e - 1) - 2 * ε * e) * A ≤ (e - 1) * (2 * A * ν - 1) :=
  thm6_window_checks_proof hN

end SixExp
