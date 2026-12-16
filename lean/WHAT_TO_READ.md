# What to read

This folder proves in Lean 4, with Lean's mathematical library (Mathlib), the arithmetic, algebraic and counting steps of the paper *Six-Exponential Effective abc Scale Slashed by Ten Orders of Magnitude*. Among them are the fourth-moment tail bound with the constant 392, the parameter inequalities and tower comparisons behind the bounds `T₆(65536(n+2))` and `T₅(262144(n+2))`, the confluent Vandermonde threshold of Theorem 2(2), and the coefficient counts of Lemma B.1. The paper's comparison step (its rerun of the comparison chain of [V, Appendix A] at the new scale) is not formalized; it enters the last step of Theorems 1(1) and 1(3) as one explicitly stated hypothesis. Every theorem is proved from Lean's standard axioms and its stated hypotheses.

The paper's claims are listed in [CLAIM_MAP.tsv](CLAIM_MAP.tsv): the Lean theorem for each formalized claim, or what is outside the formalization. The definitions are in [SixExp/Defs/Basic.lean](SixExp/Defs/Basic.lean), and the statements in [SixExp/Paper/Statements.lean](SixExp/Paper/Statements.lean).

## The setting in Lean

- `T j z`: the tower `T₀(z) = z`, `T_{j+1}(z) = 2^{T_j(z)}`. `rad n`: the product of the distinct primes dividing `n`.
- `sixS N = 2^{15000N}`, `sixA N = s⁶`, `sixL N = 2^{2^{s²}}`, `sixB N = 2^{2^{s⁴}}`, `sixK N = 2^{B⁵}`, `sixNch N = K²⁰`, `sixX N = n_ch·B`: the parameters of Table 2 at the new Witt length. `fiveL N = 2^{s³}`, `fiveB N = 2^{s¹⁴}`, `fiveK N`, `fiveX N`: the parameters of the five-level bridge of Theorem 1(3).
- `ComparisonConclusion N X`: for coprime positive integers `a + b = c` with `log c > 2^{X³}`, `log rad(abc) ≥ (1 − 1/N) log c`. This is the conclusion of the paper's own comparison step at the new scale; it is not a theorem of the cited works, and it is not formalized here.
- `lemB1Coeff p ρ j`: the coefficient `c_j = [x^j]((1 − x)^ρ ∑_{d=1}^{p−1} x^d/d)` in `𝔽_p[x]` of eq. (B.2).
- Grids are finite sets with the uniform probability; fourth moments `‖x‖₄, ‖y‖₄ ≤ Δ` are stated as `∑ x⁴ ≤ #grid · Δ⁴`.

## Proved

Each summary inherits every hypothesis of its Lean theorem; the statements in [SixExp/Paper/Statements.lean](SixExp/Paper/Statements.lean) are the exact claims.

- Theorem 1(1), the tail and the counting margin: `thm1_tail_392` (eq. (2.3): the two exceptional counts with their exact support indicators are at most `392Δ⁴/ε²` on any finite grid), `thm1_tail_constant`, `thm1_markov_event` (the event `{x, y ≤ 0.06ε}` has probability at least `1 − 2(5/12)⁴` when `Δ ≤ ε/40`), `thm1_candidate_constant` (eq. (2.2)), `thm1_total_cost_constant`, `thm1_three_system_surplus` (three exceptional counts lie strictly below the candidate count), `thm1_delta_ratio` (eq. (2.1): `4/h < ε/40` at `s = 2^{15000N}`, `N ≥ 2`).
- Theorem 1(1), steps (1)–(4) of the proof: `thm1_step1`, `thm1_step2`, `thm1_step3`, `thm1_step4` (with `z = 65536N`: `B⁶ < T₃(z)`, `X³ < T₄(z)`, `2^{X³} ≤ T₅(z)/2 < log T₆(z)`), and `sec1_radical_criterion` (§1.2: `c ≤ r^{1+η}` if and only if `log r ≥ (1 − 1/N) log c`).
- Theorem 1(3): `thm1_3_checks` (with `L = 2^{s³}`, `B = 2^{s¹⁴}`, `z = 262144N`: the scale checks of its proof and `2^{X³} < log T₅(z)`).
- The last steps of Theorems 1(1) and 1(3), given the comparison step: `thm1_1_from_comparison` gives eq. (1.1), `c ≤ max{T₆(65536(n+2)), rad(abc)^{1+1/(n+1)}}`, from `ComparisonConclusion (n+2) (sixX (n+2))`; `thm1_3_from_comparison` gives eq. (1.2) with `T₅(262144(n+2))` from `ComparisonConclusion (n+2) (fiveX (n+2))`.
- Theorem 2(2) as a whole: `thm2_2_extraction` (eq. (1.5): over any field of characteristic `p`, with `D_k F` the coefficient of `T^k` after the pure Witt increment `(z, Y) ↦ (z + T, Y + C(z, T))`, scalars `b_0, …, b_H` (`H < p`) with `z^{ρ*+pd*}[Y^{d*}]G_{ρ*} = ∑_k b_k z^k D_k F` for all such `F` and all values exist if and only if `N_tot ≤ H + 1`).
- Theorem 2, steps: `sec3_carry_binomial` (`C(p,h)/p ≡ (−1)^{h−1}/h`), `thm2_1_wronskian_product` (eq. (3.3)), `thm2_1_window_degrees` (both normalized degrees below `2^{s³}`), `thm2_2_matrix_threshold` (over any field of characteristic `p`, a functional on the confluent matrix that is `1` on the top-order column `(v, d_v)` of a chosen node `v` and `0` on all other columns exists if and only if `N_tot ≤ H + 1`), `thm2_3_loss_amplification` and `thm2_3_consequences` (the bookkeeping behind eq. (1.6) and its consequences).
- Theorem 3(2) as a whole: `thm3_2_discrete` (eq. (1.9): on finite digit-restricted grids, downward closed in the `X`-exponents and closed under digitwise transfer, `‖Z − ν‖₄ ≥ sd(Z) ≥ E[Z]/(32√3 h)` for every real `ν`, uniformly in `p`).
- Theorem 3, steps: `thm3_1_superadditive`, `thm3_2_leading_digit`, `thm3_2_fiber_mean`, `thm3_2_fiber_mean_one`, `thm3_uniform_variance`.
- Theorem 4: `thm4_1_telescoping`, `thm4_1_norm_product`, `thm4_1_height_wall` (eq. (1.11) from Hadamard's bound), `thm4_2_wire_gap` (eq. (1.12) forces `m > 2ⁿ`), `thm4_2_placewise`, `thm4_2_two_pow` (`H_obs ≥ 2^{n/3}` for `n ≥ 24`), `thm4_2_taylor_wall` (eq. (1.13)).
- Theorem 5: `thm5_probe_separator_iff` (a probe-only map with `L S₁ = I`, `L Dᵢ = 0` exists if and only if `S₁` is injective and `im S₁` meets the sum of the helper images trivially).
- Theorem 6 and Lemma B.1: `lemB1_partial_fraction`, `lemB1_low_identity`, `lemB1_count` (at least `(p−1)/2` nonzero `c_j`), `lemB1_pairs` (at least `B_pair(p−1)/4` pairs), `thm6_pair_count`, `thm6_surplus` (`B_pair^{2s−4}(s⁵/5)^b > (2A+1)^{2s}` for `b ≥ 0.48s`), `thm6_window_checks`.

## What the assembled theorems take as given

- `ComparisonConclusion`: the paper's comparison step, which reruns the rational specialization of [V, Appendix A] at `s = 2^{15000N}` (respectively, in the bridge setting of Theorem 1(3), under its degree hypotheses on `B_el` and `R_α`), using the contact bounds of [W], the degree and comparison steps of [V] and [ACH, Theorem A.1]. Not formalized here. Used only by `thm1_1_from_comparison` and `thm1_3_from_comparison`.

## Where the Lean proofs take another route

- `thm2_2_extraction`: the printed proof inverts the truncated logarithm `W = c(V)` to pass to the confluent matrix; the Lean proof identifies the truncated row spaces with the operator `-(1 + V) d/dV`, which sends `c` to `1` modulo `V^{p-1}`, and then applies the confluent matrix threshold (`thm2_2_matrix_threshold`). It does not need the paper's `S ⊆ {0, …, p-1}`, `N_tot ≤ p` or odd `p`.
- `thm1_tail_392`: the printed proof bounds `E[x³y]` by Hölder's inequality; the Lean proof uses `x³y ≤ (3x⁴ + y⁴)/4`, which gives the same bound `Δ⁴`.

## Outside the formalization

The general Witt-vector elimination, contact and comparison arguments (the explicit two-slot carry formula behind Theorem 2(2) is formalized): Theorems 1(1) and 1(3) as wholes (their comparison step), Theorem 1(2), the elimination identity of Theorem 2(1), the index tracking of Theorem 2(3), Theorem 2(4), the measure-theoretic inequality of Theorem 3(1), the endpoint packets of Theorem 4(1), the wire charges of Theorem 4(2), Theorem 4(3), the decoder identity of Theorem 5, and the contact space and carry injection of Theorem 6 and Lemma B.1. See [CLAIM_MAP.tsv](CLAIM_MAP.tsv).

## How the release was checked

The proofs use Lean 4.35.0 and Mathlib v4.35.0. The command in [README.md](README.md) builds every proof, checks the hashes of the frozen statement files and compares the axioms that Lean reports for each theorem with [AUDIT.md](AUDIT.md). The verifier compared the definitions and statements with the paper before reading the proof bodies. The full export of all safe declarations was replayed independently, and all seven checker runs passed: Lean's kernel in its default and paranoid modes, lean4lean, con-leche, con-ron, and NanoDa (the version bundled with the comparator and the standalone NanoDa 0.4.32, two runs of one implementation). `lake comparator` accepted all forty-three statements of [comparator/Challenge.lean](../comparator/Challenge.lean) in its standard and `--paranoid` modes, permitting only the axioms `propext`, `Classical.choice` and `Quot.sound`.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).
