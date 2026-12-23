# Kronheimer–Mrowka's Rank Conjecture Settled for All Rational Homology 3-Spheres and Their Knots

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** v3  
**Permanent record:** https://mathpreprints.org/UGPOQ.ZPGDM  
**Preprint (Zenodo, v3):** https://doi.org/10.5281/zenodo.25564272  
**Zenodo (all versions):** https://doi.org/10.5281/zenodo.25449962  
**Hexagon:** https://hexagonmath.org/2612.05111  

## Abstract

We prove that framed instanton homology and hat Heegaard Floer homology over the complex numbers are isomorphic as vector spaces for every closed connected oriented rational homology three-sphere, settling the Kronheimer–Mrowka rank conjecture over `ℂ` in this setting. In particular, the two definitions of an L-space over the complex numbers coincide. More generally, for every nonempty balanced sutured three-manifold with vanishing second integral homology, we prove that sutured instanton homology and sutured Heegaard Floer homology over the complex numbers have equal dimension; this includes the knot homologies of every knot in every rational homology three-sphere. The comparison is noncanonical. We reduce the sutured statement to the Alexander-graded comparison for knots in the three-sphere by combining drilling along vertical arcs, large twists of the sutures, and a stabilized partial open book on the complementary handlebody.

## Files

- `paper/kronheimer_mrowka_instanton_heegaard_floer_v3.pdf` — Frozen `v3` manuscript PDF (16 pages).
- `paper/kronheimer_mrowka_instanton_heegaard_floer_v3.tex` — Standalone public LaTeX source for `v3`.
- `lean/`, `comparator/` — Pure-Mathlib Lean 4 companion and `lake comparator` challenge harness (pinned at tag [`v2`](https://github.com/david44hello/paper_kronheimer-mrowka-instanton-heegaard-floer/tree/v2/lean), Apache License 2.0).
- Earlier releases: tags [`v1`](https://github.com/david44hello/paper_kronheimer-mrowka-instanton-heegaard-floer/tree/v1) and [`v2`](https://github.com/david44hello/paper_kronheimer-mrowka-instanton-heegaard-floer/tree/v2).

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_kronheimer-mrowka-instanton-heegaard-floer/tree/v2/lean (checked with `lake comparator` using `nanoda` 0.4.32). 7 of 17 checked statements are proved unconditionally (six standalone pure-Mathlib engines covering Laurent-polynomial cancellation and spectral-sequence collapse for Lemma 2.1, homological vanishing, spanning trees, and Euler-characteristic identities for Lemma 3.2, exact-triangle rank additivity and linear slope limits for Lemma 3.3, dual-functional admissibility, exact Spin-c fibers, and clean-copy partitions for Theorem 4.1, sign-gauge chain isomorphisms, bigon cancellation, graded polygon Leibniz maps, and area-filtered triangular matrices for Theorem 4.1, and arithmetic slope obstructions for Remark 5.4, together with one concrete finite-dimensional non-vacuity witness inhabiting all nine interface structures), and 10 (the abstract deductions of Lemmas 2.1–2.2, Theorem 2.3, Lemmas 3.1–3.3, Theorems 4.1 and 5.1, and Corollaries 5.2–5.3) are proved from explicit typed interface structures encoding the cited Floer-homology, contact-handle, and surface decomposition results cited from Baldwin, Li, Sivek, and Ye, 2026, Jia, 2026, Li and Ye, 2024 and 2022, Kronheimer and Mrowka, 2010, Juhasz, 2006 and 2008, Alishahi and Miller, 2025, Etnyre and Ozbagci, 2008, Honda, Kazez, and Matic, 2009, Baldwin and Sivek, 2016, and Juhasz and Zemke, 2020 together with the paper's unformalized three-manifold, contact-topology, and symplectic-Floer constructions, passed as theorem inputs (not formalized in Lean, and not custom Lean axioms). Instantiation of the nine interface structures for actual three-manifolds and Floer chain complexes, the three-manifold, contact-handle, collar-isotopy, Heegaard-triple, and analytic holomorphic-curve constructions, and the unconditional topological statements of Theorems 2.3, 4.1, and 5.1, Corollaries 5.2–5.3, and Lemmas 2.1–3.3 are not formalized as stated.

## Rights & Licensing

- **Manuscript and LaTeX source (`paper/`):** Copyright © Dave Goel 2026–now. All rights reserved.
- **Lean 4 formalization companion (`lean/`, `comparator/`) and repository metadata/documentation:** Copyright © Dave Goel 2026–now. Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE), [`LICENSE-APACHE`](LICENSE-APACHE), and [`NOTICE`](NOTICE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](timestamps/v1/SHA256SUMS.txt) (2 files: PDF, source archive) | RFC 3161 (DigiCert): `2026-12-20 12:05:20 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980924** (`2026-12-20 12:34:03 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](timestamps/v2/SHA256SUMS.txt) (28 files: PDF, source archive, lean/, comparator/) | RFC 3161 (DigiCert): `2026-12-20 16:10:59 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980952** (`2026-12-20 16:21:22 UTC`)
- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](timestamps/v3/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-23 11:49:32 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981310** (`2026-12-23 13:40:58 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
