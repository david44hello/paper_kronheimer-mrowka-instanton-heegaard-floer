# Cryptographic Timestamp Proof — paper_kronheimer-mrowka-instanton-heegaard-floer (v3)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_kronheimer-mrowka-instanton-heegaard-floer (v3)`
- **Proof Package Generated:** `2026-12-23 11:49:33 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `2ee66d99cf4bfa19a394f85215c09e1b8fc97ade7d489dd3240ccd060ec4cc4e`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 11:49:32 UTC** (signed by DigiCert, serial `0xF89B70419E09DCD3D23F0D9A15399DAB`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 11:49 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `kronheimer_mrowka_instanton_heegaard_floer_v3_frozen.pdf` | 569,536 | `d21f8b964056c5609748e42ecac03ee3a7a5a1ef692b0f4790bb25b6db77497f` |
| `kronheimer_mrowka_instanton_heegaard_floer_v3.tex` | 76,908 | `28d21324f5c3bddf17630f96b05cb85e1c544f825ffe8404081869c5bd8adfe4` |
| `kronheimer_mrowka_instanton_heegaard_floer_v3_source.zip` | 23,941 | `33891dc90c591b5e21c0883a37e494cd3a1122d92e66d2d4a86987e17d44bfbe` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `2ee66d99cf4bfa19a394f85215c09e1b8fc97ade7d489dd3240ccd060ec4cc4e`) at **`2026-12-23 11:49:32 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `kronheimer_mrowka_instanton_heegaard_floer_v3_frozen.pdf.tsr` certifies `kronheimer_mrowka_instanton_heegaard_floer_v3_frozen.pdf` (SHA-256 `d21f8b964056c5609748e42ecac03ee3a7a5a1ef692b0f4790bb25b6db77497f`) at **`2026-12-23 11:49:32 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `2ee66d99cf4bfa19a394f85215c09e1b8fc97ade7d489dd3240ccd060ec4cc4e`) — **Pending Bitcoin confirmation — submitted 2026-12-23 11:49 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `kronheimer_mrowka_instanton_heegaard_floer_v3_frozen.pdf.ots` certifies `kronheimer_mrowka_instanton_heegaard_floer_v3_frozen.pdf` (SHA-256 `d21f8b964056c5609748e42ecac03ee3a7a5a1ef692b0f4790bb25b6db77497f`) — **Pending Bitcoin confirmation — submitted 2026-12-23 11:49 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25564272
- **GitHub:** https://github.com/david44hello/paper_kronheimer-mrowka-instanton-heegaard-floer/tree/v3
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25564272`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Wayback Machine** (`https://github.com/david44hello/paper_kronheimer-mrowka-instanton-heegaard-floer/tree/v3`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_kronheimer-mrowka-instanton-heegaard-floer`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `kronheimer_mrowka_instanton_heegaard_floer_v3_frozen.pdf` and `kronheimer_mrowka_instanton_heegaard_floer_v3_frozen.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
