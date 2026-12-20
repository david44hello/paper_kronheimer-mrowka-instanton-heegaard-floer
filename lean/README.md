# Kronheimer–Mrowka Instanton vs Heegaard Floer Comparison — Lean 4 Formalization

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_kronheimer-mrowka-instanton-heegaard-floer).

This folder contains the Lean 4 formalization of the main deductions and supporting algebraic, homological, and linear-algebraic cores of the paper: Alexander-graded equality for knots in `S^3` (Lemma 2.1), handlebody reduction to a Seifert surface complement and handlebody base case (Lemma 2.2 and Theorem 2.3), connected reduction and vertical-arc homological drilling (Lemmas 3.1 and 3.2), the instanton large-twist slope limit (Lemma 3.3), the signed sutured Floer large-twist bound and slope limit (Theorem 4.1), the main complex vector space comparison and `E^2`-collapse of Jia's spectral sequence for all nonempty `H_2`-acyclic balanced sutured three-manifolds (Theorem 5.1), the rational homology three-sphere comparison and complex L-space equivalence (Corollary 5.2), the knot homology comparison in all rational homology three-spheres (Corollary 5.3), arithmetic and slope witnesses for the obstructions beyond `H_2 = 0` (Remark 5.4), and a finite-dimensional consistency witness for the interface structures.

All 17 mapped proofs use only Lean's three standard kernel axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms and zero `sorry`. Six supporting cores and the interface consistency witness are proved unconditionally in Mathlib; the ten numbered paper deductions take explicitly named, source-cited Floer-homology, three-manifold, and paper-specific geometric/analytic interface structures directly as theorem hypotheses.

For a theorem-by-theorem reading guide, exact scope boundaries (including Remark 5.4 exclusions), and verification details, see [WHAT_TO_READ.md](WHAT_TO_READ.md).

## How to verify

1. Install [elan](https://github.com/leanprover/elan) (which automatically selects the Lean toolchain pinned in `lean-toolchain`).
2. From this `lean/` directory, run:

```bash
./scripts/check.sh
```

A full build from empty prints the following final lines on success:

```text
Audited 17 distinct declarations across 17 mapped rows (0 unmapped).
PASS AUDIT.md matches the permitted axiom reports.
PASS Build, source scan and mapped declaration audit.
```

To inspect every mapped theorem signature and its kernel axiom dependencies directly after building, run `lake env lean PrintAxioms.lean`.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).
