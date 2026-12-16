# Six-Exponential Effective abc Scale Slashed by Ten Orders of Magnitude

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Release:** `v1.13` (December 16, 2026)  
**Preprint (Hexagon):** [hexagon:2612.02923](https://hexagonmath.org/2612.02923)  
**Archive (Zenodo, all versions):** [doi:10.5281/zenodo.25295367](https://doi.org/10.5281/zenodo.25295367)

This repository contains the frozen manuscript (`v1.13`), public LaTeX source, and Lean 4 formalization companion (`lean/` and `comparator/`) for *Six-Exponential Effective abc Scale Slashed by Ten Orders of Magnitude*.

## Summary

For coprime positive integers `a_0 + b_0 = c_0`, `n >= 0`, and `η := 1/(n+1)`, we prove `c_0 <= max(T_6(65536(n+2)), rad(a_0 b_0 c_0)^{1+η})`, where `T_0(z) = z` and `T_{j+1}(z) = 2^{T_j(z)}`. Retaining exact support indicators in the fourth-moment tail bound on Witt-vector grids lowers the top scale `10^{15}(n+2)` in the rational effective `abc` tower by more than ten orders of magnitude while remaining at six exponential levels.

## Repository Contents

| Path | Description |
| --- | --- |
| `paper/goel_six_exp_abc_scale_v1.13.pdf` | Frozen `v1.13` manuscript PDF (21 pages) |
| `paper/goel_six_exp_abc_scale_v1.13.tex` | Public LaTeX source for `v1.13` |
| `lean/` | Pure-Mathlib Lean 4 (`v4.35.0`) formalization companion |
| `comparator/` | Frozen statement definitions and `lake comparator` configuration (`nanoda 0.4.32`) |
| `SHA256SUMS` | SHA-256 checksums for the manuscript, source, repository metadata, and frozen Lean statement digest |

## Lean 4 Verification Scope

- **Verified declarations (`41` unconditional `PROVED` + `2` `PROVED GIVEN` = `43` mapped declarations, `0` custom axioms):** Theorem 2(2) and the discrete harmonic fluctuation bound of Theorem 3(2) in full, plus key steps of the other proofs in Lean 4 (`v4.35.0`, checked with `lake comparator` using `nanoda 0.4.32`): the fourth-moment tail bound with constant `392`, parameter inequalities and tower comparisons behind Theorems 1(1) and 1(3), numerical degree comparisons behind Theorem 2(1), inequality steps of Theorem 4, separator equivalence of Theorem 5, and counting steps of Theorem 6 and Lemma B.1.
- **Scope boundary:** The comparison step of Theorem 1 and the general Witt-vector elimination and contact arguments remain outside the formalization.

See [`lean/README.md`](lean/README.md), [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv), and [`lean/AUDIT.md`](lean/AUDIT.md) for the complete statement map and verification details.

## How to Verify

```bash
cd lean
bash scripts/check.sh
```

## Companion Papers in This Five-Paper Series

| Paper | Title | Repository | Hexagon | Zenodo (all versions) |
| --- | --- | --- | --- | --- |
| Paper 1 | *Conjugate Configurations Flip the Discriminant Penalty Negative and Unlock Exception-Free Extended abc* | [`david44hello/paper_conjugate-configurations-extended-abc`](https://github.com/david44hello/paper_conjugate-configurations-extended-abc) | [2612.02916](https://hexagonmath.org/2612.02916) | [doi:10.5281/zenodo.25295346](https://doi.org/10.5281/zenodo.25295346) |
| Paper 2 | *Spanning Curves Break the Wronskian Barrier That Traps Universal Logarithmic Jets* | [`david44hello/paper_spanning-curves-wronskian-barrier`](https://github.com/david44hello/paper_spanning-curves-wronskian-barrier) | [2612.02917](https://hexagonmath.org/2612.02917) | [doi:10.5281/zenodo.25295348](https://doi.org/10.5281/zenodo.25295348) |
| Paper 3 | *Berkovich Trees Rule Out the Extremal Wronskian Models That Survive Every Local Test* | [`david44hello/paper_berkovich-trees-wronskian-models`](https://github.com/david44hello/paper_berkovich-trees-wronskian-models) | [2612.02920](https://hexagonmath.org/2612.02920) | [doi:10.5281/zenodo.25295355](https://doi.org/10.5281/zenodo.25295355) |
| Paper 4 | *Relative Height Laws Halve Szpiro's Generic Discriminant Slope and Unlock Asymptotic Fermat* | [`david44hello/paper_relative-szpiro-slope-asymptotic-fermat`](https://github.com/david44hello/paper_relative-szpiro-slope-asymptotic-fermat) | [2612.02922](https://hexagonmath.org/2612.02922) | [doi:10.5281/zenodo.25295362](https://doi.org/10.5281/zenodo.25295362) |
| Paper 5 | *Six-Exponential Effective abc Scale Slashed by Ten Orders of Magnitude* | [`david44hello/paper_six-exponential-effective-abc`](https://github.com/david44hello/paper_six-exponential-effective-abc) | [2612.02923](https://hexagonmath.org/2612.02923) | [doi:10.5281/zenodo.25295367](https://doi.org/10.5281/zenodo.25295367) |

## License

- Manuscript (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- Lean 4 formalization companion, comparator configuration, and repository documentation (`lean/`, `comparator/`, and root documentation): Copyright (C) Dave Goel 2026–now. Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE) and [`LICENSE-APACHE`](LICENSE-APACHE).
