# Cryptographic Timestamp Proof — paper_kronheimer-mrowka-instanton-heegaard-floer (v4)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_kronheimer-mrowka-instanton-heegaard-floer (v4)`
- **Proof Package Generated:** `2026-12-24 18:21:06 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `ffb0dd9bb324c21ec22a587dee17a48ea7b8adbcf2fd9eda54ff3a7ab60990fc`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-24 18:20:59 UTC** (signed by DigiCert, serial `0xC168849408AB88B851613C0833236FBE`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-24 18:21 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `kronheimer_mrowka_instanton_heegaard_floer_v4.pdf` | 677,908 | `dcc3c3b8819ed025696c3de31ebd18bb776139408eb162460b691c2ec15a800e` |
| `kronheimer_mrowka_instanton_heegaard_floer_v4.tex` | 149,049 | `23117d4db00ed828a55c8d5197a6e9ba374ab3d7c0dede5f591825aacaca3e23` |
| `kronheimer_mrowka_instanton_heegaard_floer_v4_source.zip` | 40,043 | `5319678a457b8a62960cc90307fee6b8c7923bd48ec9538b59ee2a3430011339` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `ffb0dd9bb324c21ec22a587dee17a48ea7b8adbcf2fd9eda54ff3a7ab60990fc`) at **`2026-12-24 18:20:59 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `kronheimer_mrowka_instanton_heegaard_floer_v4.pdf.tsr` certifies `kronheimer_mrowka_instanton_heegaard_floer_v4.pdf` (SHA-256 `dcc3c3b8819ed025696c3de31ebd18bb776139408eb162460b691c2ec15a800e`) at **`2026-12-24 18:20:59 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `ffb0dd9bb324c21ec22a587dee17a48ea7b8adbcf2fd9eda54ff3a7ab60990fc`) — **Pending Bitcoin confirmation — submitted 2026-12-24 18:21 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `kronheimer_mrowka_instanton_heegaard_floer_v4.pdf.ots` certifies `kronheimer_mrowka_instanton_heegaard_floer_v4.pdf` (SHA-256 `dcc3c3b8819ed025696c3de31ebd18bb776139408eb162460b691c2ec15a800e`) — **Pending Bitcoin confirmation — submitted 2026-12-24 18:21 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25609474
- **GitHub:** https://github.com/david44hello/paper_kronheimer-mrowka-instanton-heegaard-floer/tree/v4
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25609474`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_kronheimer-mrowka-instanton-heegaard-floer/tree/v4`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_kronheimer-mrowka-instanton-heegaard-floer`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `kronheimer_mrowka_instanton_heegaard_floer_v4.pdf` and `kronheimer_mrowka_instanton_heegaard_floer_v4.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
