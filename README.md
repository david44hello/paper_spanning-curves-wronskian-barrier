# Spanning Curves Break the Wronskian Barrier That Traps Universal Logarithmic Jets

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** v2  
**Permanent record:** https://mathpreprints.org/NJKPA.XCAIQ  
**Preprint (Zenodo, v2):** https://doi.org/10.5281/zenodo.25568207  
**Zenodo (all versions):** https://doi.org/10.5281/zenodo.25295348  
**Hexagon:** https://hexagonmath.org/2612.02917  

## Summary

For nonzero sections `f_0, ..., f_n` of a degree-`d` line bundle on a smooth projective curve `C` in characteristic zero summing to zero without common zeros and spanning dimension `n`, no universal regular logarithmic jet differential beats the divided logarithmic Wronskian bound `binom(n, 2) χ`. Globally, curve geometry breaks `binom(n, 2)` in six regimes (moving families, three marks in any genus, rank-`<= 2` five-term circuits, four rational marks via exact computation, symmetry, and equivariant covers) and reduces five rational and four elliptic marks to finite algebra.

## Repository Contents

- `paper/spanning_curves_wronskian_barrier_v2.pdf` — Frozen `v2` manuscript PDF (34 pages).
- `paper/spanning_curves_wronskian_barrier_v2.tex` — Public LaTeX source for `v2`.
- `lean/`, `comparator/` — Pure-Mathlib Lean 4 companion and `lake comparator` challenge harness (pinned at tag [`v1.23`](https://github.com/david44hello/paper_spanning-curves-wronskian-barrier/tree/v1.23/lean), Apache License 2.0).
- Earlier release: tag [`v1.23`](https://github.com/david44hello/paper_spanning-curves-wronskian-barrier/tree/v1.23).

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_spanning-curves-wronskian-barrier/tree/v1.23/lean (checked with `lake comparator` using `nanoda` 0.4.32). 16 of 24 checked statements are proved unconditionally (genus-0 bounds of Section 2.1 and equation 1.1, Theorem 3 part 1, Theorem 4, Theorem 6 part 1 range, Theorem 2 equality and bound with Lebl–Peters Theorem 2.4 proved in Lean, the coordinate-subspace verification of equation 2.1 for the 60-row model of Theorem 1 part 3, sharp expansions of Sections 4.1 and 5, Section 7.2 determinant bound, and Appendix E quartic step), and 8 (abstract order-array bounds for equation 1.1, Section 2.1, Theorem 3(1), Theorem 4, and Theorem 6 degree ranges) are proved from the coordinate-subspace Wronskian bounds (2.1) of Section 2.1 formalized in Lean only in genus 0, passed as theorem inputs (not formalized in Lean, and not custom Lean axioms). Theorem 1 beyond the coordinate-subspace verification of its five-term model, pencil covers in Theorem 2, Theorem 3(2), Lemma 4.2, Theorem 5, Theorem 6 beyond degree ranges and determinant bound, and Theorem 7 beyond Appendix E are not formalized as stated.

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

- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](timestamps/v2/SHA256SUMS.txt) (2 files: PDF, source archive) | RFC 3161 (DigiCert): `2026-12-23 14:19:05 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981317** (`2026-12-23 15:06:02 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
