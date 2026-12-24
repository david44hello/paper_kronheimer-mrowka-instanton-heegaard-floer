# Kronheimer-Mrowka's Rank Conjecture Settled for All Rational Homology 3-Spheres and Their Knots

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v4` (2026-12-24)  
**Permanent record:** https://mathpreprints.org/UGPOQ.ZPGDM  
**Preprint (Zenodo, v4):** https://doi.org/10.5281/zenodo.25609474  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25449962  
**Hexagon Math:** https://hexagonmath.org/2612.05111

## Abstract

In 2010 Kronheimer and Mrowka conjectured that instanton homology and Heegaard Floer homology agree over the complex numbers. We prove this for every rational homology three-sphere: its framed instanton homology and the hat version of its Heegaard Floer homology are isomorphic as complex vector spaces. In particular, over the complex numbers the two theories have the same L-spaces, the manifolds whose homology is as small as possible.

We also prove that the corresponding homologies of a knot are isomorphic, for every knot in a rational homology three-sphere. Both results are cases of a theorem about all balanced sutured three-manifolds with vanishing second homology. The proof drills out arcs and twists the sutures, which reduces the theorem to knots in the three-sphere. There we use a spectral sequence of Baldwin, Li, Sivek and Ye and a theorem of Jia, both from recent preprints.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_kronheimer-mrowka-instanton-heegaard-floer/tree/v2/lean (checked with lake comparator using nanoda 0.4.32). 7 of 17 checked statements are proved unconditionally (six standalone statements proved from Mathlib alone, covering Laurent-polynomial cancellation and spectral-sequence collapse for Lemma 2.1, homological vanishing, spanning trees, and Euler-characteristic identities for Lemma 3.2, exact-triangle rank additivity and linear slope limits for Lemma 3.3, dual-functional admissibility, exact Spin-c fibers, and clean-copy partitions for Theorem 4.1, sign-gauge chain isomorphisms, bigon cancellation, graded polygon Leibniz maps, and area-filtered triangular matrices for Theorem 4.1, and arithmetic slope obstructions for the first part of Section 6, together with one concrete finite-dimensional example that satisfies all nine interface structures), and 10 (the abstract deductions of Lemmas 2.1–2.2, Theorem 2.3, Lemmas 3.1–3.3, and Theorems 1.1, 1.3, 1.4, and 4.1) are proved from explicit typed interface structures encoding the cited Floer-homology, contact-handle, and surface decomposition results cited from Baldwin, Li, Sivek, and Ye, 2026, Jia, 2026, Li and Ye, 2024 and 2022, Kronheimer and Mrowka, 2010, Juhász, 2006 and 2008, Abouzaid and Manolescu, 2025, Etgü and Ozbagci, 2008, Honda, Kazez, and Matić, 2009, Baldwin and Sivek, 2016, and Juhász and Zemke, 2020 together with the paper's unformalized three-manifold, contact-topology, and symplectic-Floer constructions, passed as theorem inputs (not formalized in Lean, and not custom Lean axioms). Instantiation of the nine interface structures for actual three-manifolds and Floer chain complexes, the three-manifold, contact-handle, collar-isotopy, Heegaard-triple, and analytic holomorphic-curve constructions, and the unconditional topological statements of Theorems 1.1, 1.3, 1.4, 2.3, and 4.1 and Lemmas 2.1–3.3 are not formalized as stated. Corollary 1.2 and Propositions 4.2 and 4.3 are new in version 4 and are not formalized as stated either. The files in lean/ use the numbers of version 3: its Theorem 5.1, Corollaries 5.2 and 5.3, and Remark 5.4 are now Theorem 1.4, Theorems 1.1 and 1.3, and the first part of Section 6.

Theorem numbers as in version 4 of the paper.

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_kronheimer-mrowka-instanton-heegaard-floer/

## Contents

- `paper/kronheimer_mrowka_instanton_heegaard_floer_v4.pdf`: the paper (v4, 23 pages).
- `paper/kronheimer_mrowka_instanton_heegaard_floer_v4.tex`: its LaTeX source.
- `lean/` and `comparator/`: the Lean 4 formalization.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now. Apache License, Version 2.0.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_kronheimer-mrowka-instanton-heegaard-floer/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_kronheimer-mrowka-instanton-heegaard-floer/blob/main/timestamps/v1/SHA256SUMS.txt) (2 files: PDF, source archive) | RFC 3161 (DigiCert): `2026-12-20 12:05:20 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980924** (`2026-12-20 12:34:03 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_kronheimer-mrowka-instanton-heegaard-floer/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_kronheimer-mrowka-instanton-heegaard-floer/blob/main/timestamps/v2/SHA256SUMS.txt) (28 files: PDF, source archive, lean/, comparator/) | RFC 3161 (DigiCert): `2026-12-20 16:10:59 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980952** (`2026-12-20 16:21:22 UTC`)
- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_kronheimer-mrowka-instanton-heegaard-floer/blob/main/timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](https://github.com/david44hello/paper_kronheimer-mrowka-instanton-heegaard-floer/blob/main/timestamps/v3/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-23 11:49:32 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981310** (`2026-12-23 13:40:58 UTC`)
- **`v4`** — [`timestamps/v4/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_kronheimer-mrowka-instanton-heegaard-floer/blob/main/timestamps/v4/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v4/SHA256SUMS.txt`](https://github.com/david44hello/paper_kronheimer-mrowka-instanton-heegaard-floer/blob/main/timestamps/v4/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-24 18:20:59 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981465** (`2026-12-24 19:41:33 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
