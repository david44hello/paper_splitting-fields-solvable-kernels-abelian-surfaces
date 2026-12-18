# Hidden Symmetries Quadruple With Each Independent Two-Plane Abelian Surface

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Release:** `v2` (December 18, 2026; first version `v1`, December 17, 2026)  
**Preprint:** [Zenodo (`v2`): 10.5281/zenodo.25388312](https://doi.org/10.5281/zenodo.25388312) · [Zenodo (`v1`): 10.5281/zenodo.25330831](https://doi.org/10.5281/zenodo.25330831) · [latest version: 10.5281/zenodo.25330830](https://doi.org/10.5281/zenodo.25330830)  
**Lean 4 formalization (`v2`):** https://github.com/david44hello/paper_splitting-fields-solvable-kernels-abelian-surfaces/tree/v2/lean

This repository contains the frozen manuscript ([`paper/splitting_fields_solvable_kernels_abelian_surfaces_v2.pdf`](paper/splitting_fields_solvable_kernels_abelian_surfaces_v2.pdf), `v2`; `v1` preserved alongside), public LaTeX source ([`paper/splitting_fields_solvable_kernels_abelian_surfaces.tex`](paper/splitting_fields_solvable_kernels_abelian_surfaces.tex)), and Lean 4 formalization companion (`lean/` and `comparator/`) for *Hidden Symmetries Quadruple With Each Independent Two-Plane Abelian Surface* (Part II of a four-paper series on Chebotarev–Sato–Tate laws for abelian surfaces in number field towers).

## Summary

For `r` abelian surfaces with real multiplication or two elliptic factors whose `2r` geometric planes are pairwise projectively independent, the simultaneous splitting field of the Frobenius polynomials over a fixed field containing the coefficient fields is shown to have degree `4ʳ` at a set of primes of conditional natural density one, in every positive-density class with prescribed components; the individual splitting groups are the intransitive Klein group and the dihedral group of order eight on the ordered component, and the transitive Klein group on the exchanging component. For the restriction of scalars of a non-CM elliptic curve along a quadratic extension with geometrically nonisogenous conjugates, a two-primary line-induction criterion on solvable kernels carries the semicircle laws of Part I to positive unions of parts, and for an unrestricted kernel the inert trace has second moment one in each exchanging class. Over `ℚ`, for a mixed point field whose imaginary quadratic ordering field is the whole totally real or CM part of its solvable closure, the groups reachable under the full native line criterion have precisely the orders twice an odd number, with every finite group of such an order occurring and unbounded Fitting height. A two-primary centralizer condition extends the joint laws of Part I to such solvable kernels, and individual cycles of primes in fields of general degree are also treated.

## Repository Contents

| Path | Description |
| --- | --- |
| `paper/splitting_fields_solvable_kernels_abelian_surfaces_v2.pdf` | Frozen `v2` manuscript PDF (Part II, 54 pages) |
| `paper/splitting_fields_solvable_kernels_abelian_surfaces_v1.pdf` | Frozen `v1` manuscript PDF (Part II, 53 pages, preserved) |
| `paper/splitting_fields_solvable_kernels_abelian_surfaces.tex` | Public LaTeX source for Part II `v2` |
| `lean/` | Pure-Mathlib Lean 4 (`v4.35.0`) formalization (`38` mapped declarations across `18` `.lean` files, `0` custom axioms, `0` cited axioms) |
| `comparator/` | Sandboxed `lake comparator` challenge file (`Challenge.lean`), configuration (`comparator.json`), and verification guide (`nanoda 0.4.32`) |
| `SHA256SUMS` | SHA-256 checksums for the manuscript, source, repository metadata, and frozen statement digest |

## Lean 4 Verification Scope

- **Scope (`38` mapped declarations across `38` mapped rows of `45` total rows: `37` unconditional + `1` conditional on `GeometricBound`, `0` custom axioms, `0` cited axioms; arithmetic conclusions of Theorems C and D remain in paper):** The arithmetic conclusions of Theorems C and D remain outside the formalization. To the extent permitted by Mathlib, the main results are verified in Lean 4 (`v4.35.0`, Mathlib `v4.35.0`) from Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`) and checked with `lake comparator` using `nanoda 0.4.32`, including the degree `4ʳ` of the simultaneous splitting field of `r` Frobenius quartics with independent radicands in `(5.2)` (and density-`1` simultaneous splitting given `GeometricBound`), the subgroup attached to each part in Section 6.1(a), the finite group argument for `(6.14)`, the embedding of solvable groups in Section 6.7, and the prime-cycle integrals and appendix identities of Section 7 and Appendices A–B. See [`lean/README.md`](lean/README.md), [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv), [`lean/WHAT_TO_READ.md`](lean/WHAT_TO_READ.md), and [`comparator/README.md`](comparator/README.md) for verification instructions and theorem-by-theorem mappings.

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
