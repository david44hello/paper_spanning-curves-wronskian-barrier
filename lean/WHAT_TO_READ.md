# What to read

This folder proves in Lean 4, with Lean's mathematical library (Mathlib), the combinatorial and algebraic core of the paper *Spanning Curves Break the Wronskian Barrier That Traps Universal Logarithmic Jets*. Every theorem is proved from Lean's standard axioms and its stated hypotheses.

The paper's claims are listed in [CLAIM_MAP.tsv](CLAIM_MAP.tsv): the Lean theorem for each formalized claim, or what is outside the formalization. The definitions are in [SpanningCurves/Defs/Basic.lean](SpanningCurves/Defs/Basic.lean) and [SpanningCurves/Defs/P1Order.lean](SpanningCurves/Defs/P1Order.lean), and the statements in [SpanningCurves/Paper/Statements.lean](SpanningCurves/Paper/Statements.lean).

## The setting in Lean

- `OrderArray B n`: the order array of `n + 1` sections `f_0, …, f_n` of a degree-`d` line bundle with marks `B` (the reduced union of their zero sets): `ord P i = ord_P(f_i)`, with every column summing to `d`.
- `chi B g`: `χ = 2g − 2 + |B|`.
- `CoordSubspaceBounds A χ`: the coordinate-subspace Wronskian bounds (2.1) of Section 2.1: for every nonempty proper set `I` of indices, of size `j`, `∑_{P ∈ B} min_{i ∉ I} ord_P(f_i) ≤ C(j, 2)·χ`.
- `ColumnsDistinct A`: the columns of the order array are pairwise distinct. `affineRank A`: the affine dimension over `ℚ` of the columns, which the paper identifies with the multiplicative rank of the tuple (Section 1).
- `P1Tuple k n d`: nonzero binary forms `f_0, …, f_n` of degree `d` over a field `k`, with no common zero in `ℙ¹(k)` and `f_0 + ⋯ + f_n = 0`; `Nondegenerate` (no nonempty proper subsum vanishes), `IsCircuit` (they span an `n`-dimensional space), `marks` (their zero set in `ℙ¹(k)`). `ordAt f p` is the order of vanishing of `f` at `p`.
- `LeblPetersTheorem24`: the statement of Lebl and Peters [LP11, Theorem 2.4] with the notions of their Definition 2.1.

## Proved

Each summary below inherits every hypothesis of its Lean theorem; the statements in [SpanningCurves/Paper/Statements.lean](SpanningCurves/Paper/Statements.lean) are the exact claims.

On `ℙ¹`, over an algebraically closed field of characteristic zero, without further external inputs:

- `eq_2_1_P1` (Section 2.1 in genus `0`): for a circuit of binary forms, every column of the order array sums to `d`, and the bounds (2.1) hold with `χ = b − 2`.
- `eq_1_1_P1` ((1.1) in genus `0`): `d ≤ C(n, 2)(b − 2)`.
- `thm3_1_P1` (Theorem 3(1) in genus `0`): a five-term circuit with three marks has `d ≤ 5`.
- `thm4_rank_two_P1` (Theorem 4 in genus `0`): a five-term circuit whose order columns have affine dimension at most `2` over `ℚ` has `d ≤ 5(b − 2)`.
- `thm6_1_P1` (Theorem 6(1), first clause): a five-term circuit with five marks and `d > 15` has `d ∈ {16, 17, 18}`.
- `thm2_equality` (Theorem 2, equality for every `n ≥ 2`): a nondegenerate circuit of degree `2n − 3` with three marks.

For order arrays, given the bounds (2.1):

- `eq_1_1_wronskian_bound` ((1.1)): `d ≤ C(n, 2)·χ`.
- `sec2_1_two_zeros`, `sec2_1_sorted_bound`, `sec2_1_three_le_marks` (Section 2.1): every row has at least two zero entries; the least order outside a set of `j` indices is at most `C(j, 2)·χ`; distinct columns force at least three marks.
- `thm3_1` (Theorem 3(1)): five terms with three marks give `d ≤ 5χ`.
- `thm4_rank_two` (Theorem 4): five terms with distinct columns of affine dimension at most `2` give `d ≤ 5χ`, for any number of marks.
- `thm6_1_degree_range`, `thm6_2_degree_range` (Theorem 6, first clauses): `d ∈ {16, 17, 18}` for five marks in genus `0` with `d > 15`; `d ∈ {21, 22, 23, 24}` for four marks in genus `1` with `d > 20`.

Theorem 2 and the theorem of Lebl and Peters that it uses:

- `lp11_theorem_2_4` ([LP11, Theorem 2.4], proved here): if `P ∈ ℝ[X₀, X₁, X₂]` is homogeneous, nonzero, vanishes on `X₀ + X₁ + X₂ = 0` and is indecomposable, its p-degree is at most `2N(P) − 5`.
- `thm2_bound_unconditional` (Theorem 2): a nondegenerate tuple of binary forms (`n ≥ 2`, `d > 0`) with three marks has `d ≤ 2n − 3`.
- `thm2_bound`: the same bound from the statement `LeblPetersTheorem24` taken as a hypothesis; `thm2_bound_unconditional` applies it with `lp11_theorem_2_4`.

Without further external inputs:

- `thm1_3_n4_model` (Theorem 1(3) for `n = 4`, Appendix A.2): the order array whose 60 rows are the distinct permutations of `(0, 0, 4, 10, 15)` has distinct columns, degree `348 = 6χ` (`g = 0`, `χ = 58`), and satisfies every inequality (2.1).
- `thm2_sharp_expansion`, `thm2_identity_n6`, `thm4_identity_n4` (Sections 4.1 and 5): `t^{2n−3} + (1 − t)^{2n−3}` is a combination of `1, z, …, z^{n−2}` (`z = t(1 − t)`) with all coefficients nonzero, and the two printed expansions for `n = 6` and `n = 4`.
- `thm6_2_det_bound` (Section 7.2): a square nonnegative integer block whose columns each sum to `d` has `|det| ≤ d^m`.
- `thm7_3_b4_coeff`, `thm7_3_quartic` (Appendix E): the `z^4`-coefficient of `(1 − z)^a(1 + z)^{12 − a}` is `(w^4 − 64w^2 + 360)/24` with `w = 12 − 2a` and never equals `−3`; `w^4 − 64w^2 + 432 = 0` has no integer solution.

## What the theorems take as given

- The coordinate-subspace Wronskian bounds (2.1) (`CoordSubspaceBounds`): proved in Section 2.1 of the paper on any smooth projective curve; proved here in genus `0` only (`eq_2_1_P1`). A hypothesis of the order-array theorems listed above.
- [LP11, Theorem 2.4] (`LeblPetersTheorem24`): J. Lebl and H. Peters, *Polynomials constant on a hyperplane and CR maps of hyperquadrics*, Moscow Math. J. 11 (2011), no. 2, 285–315, Theorem 2.4, with the notions of their Definition 2.1. A hypothesis of `thm2_bound` only; it is proved here as `lp11_theorem_2_4`, so `thm2_bound_unconditional` takes nothing as given.

## Where the Lean proofs take another route

- `lp11_theorem_2_4`: on the Newton diagram of `P/(X₀ + X₁ + X₂)`, the Lean proof uses cuts at two coordinate thresholds to grow a full triangle from a boundary point, then counts sign changes along its diagonal levels, instead of the connected-path argument of Lebl and Peters.
- `eq_2_1_P1`: the Wronskian is taken in an affine chart with no mark at infinity, after an invertible change of coordinates, and for a basis of polynomials of distinct degrees.
- `thm4_rank_two`: as in the paper, rows on the same edge are merged and the three-, four- and five-row cases are treated; the quadrilateral and pentagon cases are proved by explicit inequalities in coordinates.
- `thm6_2_det_bound`: by expanding the product of the column sums over all functions, instead of Hadamard's inequality.
- `thm1_3_n4_model`: by a finite check of the explicit table.

## Outside the formalization

Theorem 1 apart from the coordinate inequalities of 1(3) for `n = 4`; the covers along a pencil in Theorem 2; Theorem 3(2) and Lemma 4.2; Theorem 5; Theorem 6 beyond its degree ranges and the determinant bound; Theorem 7 beyond the `b = 4` step of Appendix E. See [CLAIM_MAP.tsv](CLAIM_MAP.tsv).

## How the release was checked

The proofs use Lean 4.35.0 and Mathlib v4.35.0. The command in [README.md](README.md) builds every proof, checks the hashes of the frozen statement files and compares the axioms that Lean reports for each theorem with [AUDIT.md](AUDIT.md). The definitions and statements were independently checked against the paper and the cited theorem. The full export of every declaration was replayed independently, and all seven checker runs passed: Lean's kernel in its default and paranoid modes, lean4lean, con-leche, con-ron, and NanoDa (the version bundled with the comparator and the standalone NanoDa 0.4.32, two runs of one implementation). `lake comparator` accepted all twenty-four statements of [comparator/Challenge.lean](../comparator/Challenge.lean) in its standard and `--paranoid` modes, with the standalone NanoDa 0.4.32, permitting only the axioms `propext`, `Classical.choice` and `Quot.sound`.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).
