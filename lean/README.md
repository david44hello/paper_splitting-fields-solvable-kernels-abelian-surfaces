# Lean proofs: the algebra and finite group theory in the proofs of Hidden Symmetries Quadruple With Each Independent Two-Plane Abelian Surface

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_splitting-fields-solvable-kernels-abelian-surfaces).

This folder proves in Lean 4, with Lean's mathematical library, the algebra, finite group theory and calculus that the proofs of Theorems C and D use. For Theorem C: the simultaneous splitting field of r Frobenius quartics with independent radicands has degree 4ʳ, and so at density one given the paper's Chebotarev bounds; adjoining square roots of radicands of which no nonempty subset has square product gives degree 2ⁿ; the splitting field and square-power polynomial of the exchanging quartic (5.1); the discriminant form of the ordered quadratics; the count behind the probability 1/(l + 1) in GL₂(𝔽_l); and the permutation actions of the three splitting groups. For Theorem D: the finite group argument for (6.14), behind the orders twice an odd number; the parts of Section 6.1(a) form a partition; every solvable group of order twice an odd number embeds in a solvable group of order twice an odd number with no nontrivial subnormal subgroup inside it and with a normally generating involution, the finite group assertion of Section 6.7 (by another wreath-product construction than (6.11)–(6.12)); the sign kernel and the conjugacy of involutions in a group of order twice an odd number; the sufficient conditions of Section 6.8(b); and the finite examples in S₄, in S₄ ≀ C₂ and for the quartic t⁴ − t − 1. Also the identity (6.7), the normalization of the folded semicircle density (6.5), the cosine-mode and measure computations of Sections 7.2(c) and 7.4(c), the integer and character bounds of Sections 7.1 and 7.4, and identities of Appendices A and B. Every theorem is proved from Lean's three standard axioms; the density form of Theorem C also takes the paper's Chebotarev bounds as an explicit hypothesis. The arithmetic statements of Theorems C and D are not formalized.

What is proved, and what is outside the formalization: [WHAT_TO_READ.md](WHAT_TO_READ.md).

## How to verify

1. Install Lean's toolchain manager `elan`: <https://lean-lang.org/install/>.
2. In this folder, run

       bash scripts/check.sh

   It fetches the compiled Mathlib library, builds every proof, checks the hashes of the frozen statement files, and compares the axioms that Lean reports for each theorem with [AUDIT.md](AUDIT.md). It ends with these lines:

       Audited 38 distinct declarations across 38 mapped rows (7 unmapped).
       PASS Published AUDIT.md matches the permitted axiom reports.
       PASS Build, source scan and mapped declaration audit.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).
