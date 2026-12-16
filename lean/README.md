# Lean proofs: steps of the proof of the six-exponential effective abc bound

This folder proves in Lean 4, with Lean's mathematical library, the arithmetic, algebraic and counting steps of the paper *Six-Exponential Effective abc Scale Slashed by Ten Orders of Magnitude*: the fourth-moment tail bound with the constant 392 and the counting margin of Theorem 1(1), the parameter inequalities and tower comparisons behind `T₆(65536(n+2))` and `T₅(262144(n+2))`, Theorem 2(2) (the confluent Vandermonde threshold for invariant Hasse derivatives) and the window degree bounds of Theorem 2(1), Theorem 3(2) (the harmonic fluctuation bound on digit-restricted grids) with the steps of its proof, the inequality steps of Theorem 4, the separator equivalence of Theorem 5, and the counting steps of Theorem 6 and Lemma B.1. The last steps of Theorems 1(1) and 1(3) are proved from one stated input: the conclusion of the paper's comparison step at the new scale (not formalized). Every theorem is proved from Lean's standard axioms and its stated hypotheses.

What is proved, and what is outside the formalization: [WHAT_TO_READ.md](WHAT_TO_READ.md).

## How to verify

1. Install Lean's toolchain manager `elan`: <https://lean-lang.org/install/>.
2. In this folder, run

       bash scripts/check.sh

   It fetches the compiled Mathlib library, builds every proof, checks the hashes of the frozen statement files, and compares the axioms that Lean reports for each theorem with [AUDIT.md](AUDIT.md). It ends with these lines:

       Audited 43 distinct declarations across 43 mapped rows (12 unmapped).
       PASS Published AUDIT.md matches the permitted axiom reports.
       PASS Build, source scan and mapped declaration audit.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).
