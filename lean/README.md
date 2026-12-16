# Lean proofs: spanning curves and the Wronskian barrier

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_spanning-curves-wronskian-barrier).

This folder proves in Lean 4, with Lean's mathematical library, the combinatorial and algebraic core of the paper. On the projective line it proves, without further external inputs, the coordinate-subspace Wronskian bounds of Section 2.1, the bounds of Theorems 3(1) and 4, the degree range of Theorem 6(1), and the sharp examples of Theorem 2. For tables of vanishing orders on a curve of any genus it proves Theorems 3(1) and 4 and the degree ranges of Theorem 6, given the Wronskian bounds of Section 2.1. On the projective line it also proves the bound of Theorem 2 (the covers along a pencil are not formalized), together with Theorem 2.4 of Lebl and Peters that it uses, and it checks the coordinate-subspace inequalities in the 60-row model of Theorem 1(3) for five terms. Every theorem is proved from Lean's standard axioms and its stated hypotheses.

What is proved, and what is outside the formalization: [WHAT_TO_READ.md](WHAT_TO_READ.md).

## How to verify

1. Install Lean's toolchain manager `elan`: <https://lean-lang.org/install/>.
2. In this folder, run

       bash scripts/check.sh

   It fetches the compiled Mathlib library, builds every proof, checks the hashes of the frozen statement files, and compares the axioms that Lean reports for each theorem with [AUDIT.md](AUDIT.md). It ends with these lines:

       Audited 24 distinct declarations across 24 mapped rows (6 unmapped).
       PASS Published AUDIT.md matches the permitted axiom reports.
       PASS Build, source scan and mapped declaration audit.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).
