# Six-Exponential Effective abc Scale Slashed by Ten Orders of Magnitude

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** v2  
**Permanent record:** https://mathpreprints.org/HLPLQ.NDHUS  
**Preprint (Zenodo, v2):** https://doi.org/10.5281/zenodo.25568319  
**Zenodo (all versions):** https://doi.org/10.5281/zenodo.25295367  
**Hexagon:** https://hexagonmath.org/2612.02923  

## Summary

For coprime positive integers `a_0 + b_0 = c_0`, `n >= 0`, and `η := 1/(n + 1)`, we prove `c_0 <= max{T_6(65536(n + 2)), rad(a_0 b_0 c_0)^(1+η)}`, slashing the top scale `10^15(n + 2)` in the rational effective `abc` tower by more than ten orders of magnitude while remaining at six exponential levels, isolate the single-exponential degree ceiling `<= 2^(s^3)` that lowers the tower to five levels at `262144(n + 2)`, and prove four barriers inside the comparison proof together with multilinear decoder and restricted-window contact obstructions.

## Repository Contents

- `paper/six_exponential_effective_abc_v2.pdf` — Frozen `v2` manuscript PDF (21 pages).
- `paper/six_exponential_effective_abc_v2.tex` — Public LaTeX source for `v2`.
- `lean/`, `comparator/` — Pure-Mathlib Lean 4 companion and `lake comparator` challenge harness (pinned at tag [`v1.13`](https://github.com/david44hello/paper_six-exponential-effective-abc/tree/v1.13/lean), Apache License 2.0).
- Earlier release: tag [`v1.13`](https://github.com/david44hello/paper_six-exponential-effective-abc/tree/v1.13).

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_six-exponential-effective-abc/tree/v1.13/lean (checked with `lake comparator` using `nanoda` 0.4.32). 36 of 43 checked statements are proved unconditionally (Theorem 2 part 2 in full and its confluent matrix threshold, the discrete harmonic fluctuation bound of Theorem 3 part 2 in full with five helper steps, the fourth-moment tail bound of equation 2.3, Markov, counting-margin, parameter, and tower comparisons of Theorem 1 parts 1 and 3 and Section 1.2, five carry, Wronskian-product, window-degree, and loss-amplification steps of Theorem 2, the telescoping and norm-product steps of Theorem 4 part 1, the probe-separator equivalence of Theorem 5, and seven counting and coefficient bounds of Theorem 6 and Lemma B.1), and 7 (the final deductions of Theorems 1(1) and 1(3), and five height-wall, wire-gap, placewise, and Taylor-wall deductions of Theorem 4) are proved from the unformalized comparison step at the new scale for the two Theorem 1 deductions and the determinant, wire-charge (1.12), placewise, and finite-difference inequalities for the five Theorem 4 deductions, passed as theorem inputs (not formalized in Lean, and not custom Lean axioms). Theorems 1(1) and 1(3) as wholes, Theorem 1(2), general Witt-vector elimination, index tracking, Theorem 2(4), the measure-theoretic part of Theorem 3(1), endpoint packets, wire charges, Theorem 4(3), the decoder identity of Theorem 5, and the contact space and carry injection of Theorem 6 and Lemma B.1 are not formalized as stated.

## How to Verify

From the repository root:

```bash
sha256sum -c lean/FROZEN_STATEMENTS_SHA256SUMS
(cd lean && bash scripts/check.sh)
```

For the sandboxed comparator check, see [`comparator/README.md`](comparator/README.md).

## License

- Manuscript (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- Lean 4 formalization companion, comparator configuration, and repository documentation (`lean/`, `comparator/`, and root documentation): Copyright (C) Dave Goel 2026–now. Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE) and [`LICENSE-APACHE`](LICENSE-APACHE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](timestamps/v2/SHA256SUMS.txt) (2 files: PDF, source archive) | RFC 3161 (DigiCert): `2026-12-23 14:19:27 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981317** (`2026-12-23 15:06:02 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
