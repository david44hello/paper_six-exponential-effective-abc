# Kernel axiom audit

Lean reported dependencies for 43 distinct declarations in 43 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 12.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `SixExp.lemB1_count` | 55 | `Classical.choice`, `Quot.sound`, `propext` |
| `SixExp.lemB1_low_identity` | 54 | `Classical.choice`, `Quot.sound`, `propext` |
| `SixExp.lemB1_pairs` | 56 | `Classical.choice`, `Quot.sound`, `propext` |
| `SixExp.lemB1_partial_fraction` | 53 | `Classical.choice`, `Quot.sound`, `propext` |
| `SixExp.sec1_radical_criterion` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `SixExp.sec3_carry_binomial` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `SixExp.thm1_1_from_comparison` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `SixExp.thm1_3_checks` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `SixExp.thm1_3_from_comparison` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `SixExp.thm1_candidate_constant` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `SixExp.thm1_delta_ratio` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `SixExp.thm1_markov_event` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `SixExp.thm1_step1` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `SixExp.thm1_step2` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `SixExp.thm1_step3` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `SixExp.thm1_step4` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `SixExp.thm1_tail_392` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `SixExp.thm1_tail_constant` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `SixExp.thm1_three_system_surplus` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `SixExp.thm1_total_cost_constant` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `SixExp.thm2_1_window_degrees` | 22 | `Classical.choice`, `Quot.sound`, `propext` |
| `SixExp.thm2_1_wronskian_product` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `SixExp.thm2_2_extraction` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `SixExp.thm2_2_matrix_threshold` | 25 | `Classical.choice`, `Quot.sound`, `propext` |
| `SixExp.thm2_3_consequences` | 28 | `Classical.choice`, `Quot.sound`, `propext` |
| `SixExp.thm2_3_loss_amplification` | 27 | `Classical.choice`, `Quot.sound`, `propext` |
| `SixExp.thm3_1_superadditive` | 31 | `Classical.choice`, `Quot.sound`, `propext` |
| `SixExp.thm3_2_discrete` | 32 | `Classical.choice`, `Quot.sound`, `propext` |
| `SixExp.thm3_2_fiber_mean` | 34 | `Classical.choice`, `Quot.sound`, `propext` |
| `SixExp.thm3_2_fiber_mean_one` | 35 | `Classical.choice`, `Quot.sound`, `propext` |
| `SixExp.thm3_2_leading_digit` | 33 | `Classical.choice`, `Quot.sound`, `propext` |
| `SixExp.thm3_uniform_variance` | 36 | `Classical.choice`, `Quot.sound`, `propext` |
| `SixExp.thm4_1_height_wall` | 40 | `Classical.choice`, `Quot.sound`, `propext` |
| `SixExp.thm4_1_norm_product` | 39 | `Classical.choice`, `Quot.sound`, `propext` |
| `SixExp.thm4_1_telescoping` | 38 | `Classical.choice`, `Quot.sound`, `propext` |
| `SixExp.thm4_2_placewise` | 42 | `Classical.choice`, `Quot.sound`, `propext` |
| `SixExp.thm4_2_taylor_wall` | 44 | `Classical.choice`, `Quot.sound`, `propext` |
| `SixExp.thm4_2_two_pow` | 43 | `Classical.choice`, `Quot.sound`, `propext` |
| `SixExp.thm4_2_wire_gap` | 41 | `Classical.choice`, `Quot.sound`, `propext` |
| `SixExp.thm5_probe_separator_iff` | 47 | `Classical.choice`, `Quot.sound`, `propext` |
| `SixExp.thm6_pair_count` | 49 | `Classical.choice`, `Quot.sound`, `propext` |
| `SixExp.thm6_surplus` | 50 | `Classical.choice`, `Quot.sound`, `propext` |
| `SixExp.thm6_window_checks` | 51 | `Classical.choice`, `Quot.sound`, `propext` |
