# Cryptographic Timestamp Proof — paper_kronheimer-mrowka-instanton-heegaard-floer (v1)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_kronheimer-mrowka-instanton-heegaard-floer (v1)`
- **Proof Package Generated:** `2026-12-20 12:05:26 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `53d5edb91222d2917468d5a37a05892ad1392c3677f1465175f72a6fe7023925`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-20 12:05:20 UTC** (signed by DigiCert, serial `0x8CBD8CB3CE514F48A28D3F3BF1C3374F`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-20 12:05 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `kronheimer_mrowka_instanton_heegaard_floer_v1.pdf` | 534,478 | `959d6ac10be8c3f1fdaa2d6da3fb18c948b7b254166e4314b9216e34ea57f41b` |
| `kronheimer_mrowka_instanton_heegaard_floer_v1_source.zip` | 23,065 | `c42e0a239e4dc1414a4ab43eef0add2821e7d5818a8ae43109d42d04a1c8732f` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `53d5edb91222d2917468d5a37a05892ad1392c3677f1465175f72a6fe7023925`) at **`2026-12-20 12:05:20 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `kronheimer_mrowka_instanton_heegaard_floer_v1.pdf.tsr` certifies `kronheimer_mrowka_instanton_heegaard_floer_v1.pdf` (SHA-256 `959d6ac10be8c3f1fdaa2d6da3fb18c948b7b254166e4314b9216e34ea57f41b`) at **`2026-12-20 12:05:20 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `53d5edb91222d2917468d5a37a05892ad1392c3677f1465175f72a6fe7023925`) — **Pending Bitcoin confirmation — submitted 2026-12-20 12:05 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `kronheimer_mrowka_instanton_heegaard_floer_v1.pdf.ots` certifies `kronheimer_mrowka_instanton_heegaard_floer_v1.pdf` (SHA-256 `959d6ac10be8c3f1fdaa2d6da3fb18c948b7b254166e4314b9216e34ea57f41b`) — **Pending Bitcoin confirmation — submitted 2026-12-20 12:05 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25449963
- **GitHub:** https://github.com/david44hello/paper_kronheimer-mrowka-instanton-heegaard-floer/tree/v1
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25449963`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_kronheimer-mrowka-instanton-heegaard-floer/tree/v1`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_kronheimer-mrowka-instanton-heegaard-floer`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `kronheimer_mrowka_instanton_heegaard_floer_v1.pdf` and `kronheimer_mrowka_instanton_heegaard_floer_v1.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
