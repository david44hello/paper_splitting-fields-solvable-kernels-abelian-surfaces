# Hidden Symmetries Quadruple With Each Independent Two-Plane Abelian Surface

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** v3  
**Permanent record:** https://mathpreprints.org/WAGQQ.YMGUI  
**Preprint (Zenodo, v3):** https://doi.org/10.5281/zenodo.25566214  
**Zenodo (all versions):** https://doi.org/10.5281/zenodo.25330830  
**Hexagon:** https://hexagonmath.org/2612.04533  

## Summary

Part II of a series on Chebotarev–Sato–Tate laws for abelian surfaces in towers of number fields. We prove that for `r` abelian surfaces with real multiplication or two elliptic factors whose `2r` geometric planes are pairwise projectively independent, the simultaneous Frobenius splitting field has degree `4^r` at conditional natural density one, and we develop a two-primary line-induction and centralizer criterion extending the joint semicircle laws of Part I to solvable kernels.

## Repository Contents

- `paper/splitting_fields_solvable_kernels_abelian_surfaces_v3.pdf` — Frozen `v3` manuscript PDF (53 pages).
- `paper/splitting_fields_solvable_kernels_abelian_surfaces_v3.tex` — Public LaTeX source for `v3`.
- `lean/`, `comparator/` — Pure-Mathlib Lean 4 companion and `lake comparator` challenge harness (pinned at tag [`v2`](https://github.com/david44hello/paper_splitting-fields-solvable-kernels-abelian-surfaces/tree/v2/lean), Apache License 2.0).
- Earlier releases: tags [`v1`](https://github.com/david44hello/paper_splitting-fields-solvable-kernels-abelian-surfaces/tree/v1), [`v2`](https://github.com/david44hello/paper_splitting-fields-solvable-kernels-abelian-surfaces/tree/v2).

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_splitting-fields-solvable-kernels-abelian-surfaces/tree/v2/lean (checked with `lake comparator` using `nanoda` 0.4.32). 36 of 38 checked statements are proved unconditionally (six Section 5 multiquadratic, simultaneous splitting-degree, quartic-radicand, trace-count, and splitting-group results, thirteen Section 6 part-partition, solvable finite-group realization, sign-kernel, involution-conjugacy, centralizer-test, obstruction-example, and folded-semicircle results, eight Section 7 cosine-integral, Fourier-coefficient, integer-vector, direction, and Chebyshev-positivity results, three Appendix A phase, path-form, and character-identity results, and six Appendix B exponent, recurrence, Hasse-coefficient, polynomial-row, trace-determinant, and mod-11 curve results), and 2 (the density-one splitting-degree statement of Theorem C and the twice-odd index statement of Section 6.8(c)) are proved from unformalized results of this paper (geometric upper-density Chebotarev bounds of Section 5.1 on nonempty radicand-product square events and eventually nonempty samples for Theorem C, and the native-containment step of Section 6.1 and subnormal generation by complex conjugation for Section 6.8(c)), passed as theorem inputs (not formalized in Lean, and not custom Lean axioms). The arithmetic content of Theorems C and D, Galois representations, Chebotarev–Sato–Tate laws on solvable kernels, field constructions and Fitting height in Section 6.7, analytic arguments of Sections 5.2–7.4, Lemma A.1, Propositions A.2–A.4, and completed L-function equations of Appendix B are not formalized as stated.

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

- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](timestamps/v3/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-23 12:40:37 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981310** (`2026-12-23 13:40:58 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
