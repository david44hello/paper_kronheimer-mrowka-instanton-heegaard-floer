# Kronheimer–Mrowka's Rank Conjecture Settled for All Rational Homology 3-Spheres and Their Knots

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v2` (First version: December 20, 2026 UTC; adds Lean 4 formalization companion; mathematics unchanged from `v1`)  
**Preprint:** [Zenodo (`v2`): 10.5281/zenodo.25455603](https://doi.org/10.5281/zenodo.25455603) · [Zenodo (`v1`): 10.5281/zenodo.25449963](https://doi.org/10.5281/zenodo.25449963) · [Latest version (Zenodo): 10.5281/zenodo.25449962](https://doi.org/10.5281/zenodo.25449962)  
**GitHub release tag:** [`v2`](https://github.com/david44hello/paper_kronheimer-mrowka-instanton-heegaard-floer/tree/v2) · **Lean 4 formalization:** [lean/](lean/) · **Cryptographic timestamp proofs:** [timestamps/](https://github.com/david44hello/paper_kronheimer-mrowka-instanton-heegaard-floer/tree/main/timestamps)

[Read the v2 paper](paper/kronheimer_mrowka_instanton_heegaard_floer_v2.pdf) · [v2 LaTeX source](paper/kronheimer_mrowka_instanton_heegaard_floer_v2.tex)

## Abstract

We prove that framed instanton homology and hat Heegaard Floer homology over the complex numbers are isomorphic as vector spaces for every closed connected oriented rational homology three-sphere, settling the Kronheimer–Mrowka rank conjecture over `ℂ` in this setting. In particular, the two definitions of an L-space over the complex numbers coincide. More generally, for every nonempty balanced sutured three-manifold with vanishing second integral homology, we prove that sutured instanton homology and sutured Heegaard Floer homology over the complex numbers have equal dimension; this includes the knot homologies of every knot in every rational homology three-sphere. The comparison is noncanonical. We reduce the sutured statement to the Alexander-graded comparison for knots in the three-sphere by combining drilling along vertical arcs, large twists of the sutures, and a stabilized partial open book on the complementary handlebody. To the extent permitted by Mathlib, these results are verified in Lean.

## Lean 4 Formalization

To the extent permitted by Mathlib, these results are verified in Lean 4, checked with `lake comparator` using `nanoda 0.4.32`; the exact scope is described next (zero custom axioms; strictly `[propext, Classical.choice, Quot.sound]`). All `17` mapped targets (`6` unconditional algebraic, homological, winding-separation, sign-gauge, and triangular-matrix cores; `10` conditional numbered deductions covering Theorems 2.3, 4.1, and 5.1, Corollaries 5.2 and 5.3, and Lemmas 2.1–3.3; and `1` interface consistency witness) are verified in Lean 4 (`v4.35.0`, Mathlib `v4.35.0`). Outside Mathlib `v4.35.0` and taken as explicit typed hypotheses in `lean/KronheimerMrowkaFloerComparison/Defs/FloerInterface.lean`: the cited Floer results and the 3-manifold, contact-topology, and symplectic-Floer constructions; for Remark 5.4, only the arithmetic and slope witnesses are formalized. See [`lean/README.md`](lean/README.md), [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv), and [`comparator/README.md`](comparator/README.md) for the exact scope and verification instructions.

## Files

- `paper/kronheimer_mrowka_instanton_heegaard_floer_v2.pdf` — Version `v2` preprint (16 pages, US Letter; MD5 `1816b744da4a00e543c8e458aabafe9e`)
- `paper/kronheimer_mrowka_instanton_heegaard_floer_v2.tex` — Standalone LaTeX source (`amsart`) for version `v2` (MD5 `8478397efd8f20af6a7a7cbe75214ddf`)
- `lean/` — Verified Lean 4 (`v4.35.0`, Mathlib `v4.35.0`) formalization companion
- `comparator/` — Sandboxed `lake comparator` challenge (`Challenge.lean`, `comparator.json`, `nanoda 0.4.32`)
- `timestamps/` — Cryptographic timestamp proofs (RFC 3161 and OpenTimestamps)
- `CITATION.cff` — Citation metadata
- `SHA256SUMS` — SHA-256 checksums for the `v2` release files

## Rights & Licensing

- **Manuscript and LaTeX source (`paper/`):** Copyright © Dave Goel 2026–now. All rights reserved.
- **Lean 4 formalization companion (`lean/`, `comparator/`) and repository metadata/documentation:** Copyright © Dave Goel 2026–now. Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE), [`LICENSE-APACHE`](LICENSE-APACHE), and [`NOTICE`](NOTICE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](timestamps/v1/SHA256SUMS.txt) (2 files: PDF, source archive) | RFC 3161 (DigiCert): `2026-12-20 12:05:20 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980924** (`2026-12-20 12:34:03 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](timestamps/v2/SHA256SUMS.txt) (28 files: PDF, source archive, lean/, comparator/) | RFC 3161 (DigiCert): `2026-12-20 16:10:59 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980952** (`2026-12-20 16:21:22 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
