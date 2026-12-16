# Kernel axiom audit

Lean reported dependencies for 24 distinct declarations in 24 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 6.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `SpanningCurves.eq_1_1_P1` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpanningCurves.eq_1_1_wronskian_bound` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpanningCurves.eq_2_1_P1` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpanningCurves.lp11_theorem_2_4` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpanningCurves.sec2_1_sorted_bound` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpanningCurves.sec2_1_three_le_marks` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpanningCurves.sec2_1_two_zeros` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpanningCurves.thm1_3_n4_model` | 25 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpanningCurves.thm2_bound` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpanningCurves.thm2_bound_unconditional` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpanningCurves.thm2_equality` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpanningCurves.thm2_identity_n6` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpanningCurves.thm2_sharp_expansion` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpanningCurves.thm3_1` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpanningCurves.thm3_1_P1` | 22 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpanningCurves.thm4_identity_n4` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpanningCurves.thm4_rank_two` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpanningCurves.thm4_rank_two_P1` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpanningCurves.thm6_1_P1` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpanningCurves.thm6_1_degree_range` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpanningCurves.thm6_2_degree_range` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpanningCurves.thm6_2_det_bound` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpanningCurves.thm7_3_b4_coeff` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpanningCurves.thm7_3_quartic` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
