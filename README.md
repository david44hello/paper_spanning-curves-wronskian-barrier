# Spanning Curves Break the Wronskian Barrier That Traps Universal Logarithmic Jets

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Release:** `v1.23` (December 16, 2026)  
**Preprint (Hexagon):** [hexagon:2612.02917](https://hexagonmath.org/2612.02917)  
**Archive (Zenodo, all versions):** [doi:10.5281/zenodo.25295348](https://doi.org/10.5281/zenodo.25295348)

This repository contains the frozen manuscript (`v1.23`), public LaTeX source, and Lean 4 formalization companion (`lean/` and `comparator/`) for *Spanning Curves Break the Wronskian Barrier That Traps Universal Logarithmic Jets*.

## Summary

For nonzero sections `f_0, ..., f_n` of a degree-`d` line bundle on a smooth projective curve `C` in characteristic zero summing to zero without common zeros and spanning dimension `n`, no universal regular logarithmic jet differential beats the divided logarithmic Wronskian bound `binom(n, 2) χ`. We prove sharp degree bounds for spanning curves breaking this Wronskian barrier, characterize extremal models, and resolve low-rank and three-mark regimes.

## Repository Contents

| Path | Description |
| --- | --- |
| `paper/goel_spanning_curves_v1.23.pdf` | Frozen `v1.23` manuscript PDF (34 pages) |
| `paper/goel_spanning_curves_v1.23.tex` | Public LaTeX source for `v1.23` |
| `lean/` | Pure-Mathlib Lean 4 (`v4.35.0`) formalization companion |
| `comparator/` | Frozen statement definitions and `lake comparator` configuration (`nanoda 0.4.32`) |
| `SHA256SUMS` | SHA-256 checksums for the manuscript, source, repository metadata, and frozen Lean statement digest |

## Lean 4 Verification Scope

- **Verified declarations (`15` unconditional `PROVED` + `9` `PROVED GIVEN` = `24` mapped declarations, `0` custom axioms):** Key proof steps in Lean 4 (`v4.35.0`, checked with `lake comparator` using `nanoda 0.4.32`), including the Theorem 2 bound on the projective line and its sharp examples together with a complete proof from scratch of Theorem 2.4 of Lebl and Peters; the bounds of Theorem 3(1) for three marks, Theorem 4 for multiplicative rank at most two, and the degree ranges of Theorem 6 assuming the Wronskian bounds `(2.1)` (and unconditionally in genus `0` where `(2.1)` is verified); and verification that the five-term model of Theorem 1(3) meets every bound `(2.1)`.
- **Scope boundary:** General algebraic-curve, jet-differential, and higher-genus geometric arguments remain outside the formalization.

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
