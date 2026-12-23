# Cryptographic Timestamp Proof — paper_splitting-fields-solvable-kernels-abelian-surfaces (v3)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_splitting-fields-solvable-kernels-abelian-surfaces (v3)`
- **Proof Package Generated:** `2026-12-23 12:40:38 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `7cff9118fd825a58c9b68cc076a837e6d8b3d7322276f4aaa79f3c94924e6fb1`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 12:40:37 UTC** (signed by DigiCert, serial `0x6EC273B77064226C3F18E5F71FDB0978`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 12:40 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `splitting_fields_solvable_kernels_abelian_surfaces_v3_frozen.pdf` | 728,761 | `02f3e668249fad64234e635b037818a0e67ab21fdb573c9c6aa0f5dd98805889` |
| `splitting_fields_solvable_kernels_abelian_surfaces_v3.tex` | 238,944 | `20d782b1346061a57b4f8f6873b2af771f2619e7531009987827927efcb31834` |
| `splitting_fields_solvable_kernels_abelian_surfaces_v3_source.zip` | 78,370 | `3f90c7c5169029044b83f641b48e3e3696c9ba863868c05c255d2d30d076bd10` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `7cff9118fd825a58c9b68cc076a837e6d8b3d7322276f4aaa79f3c94924e6fb1`) at **`2026-12-23 12:40:37 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `splitting_fields_solvable_kernels_abelian_surfaces_v3_frozen.pdf.tsr` certifies `splitting_fields_solvable_kernels_abelian_surfaces_v3_frozen.pdf` (SHA-256 `02f3e668249fad64234e635b037818a0e67ab21fdb573c9c6aa0f5dd98805889`) at **`2026-12-23 12:40:37 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `7cff9118fd825a58c9b68cc076a837e6d8b3d7322276f4aaa79f3c94924e6fb1`) — **Pending Bitcoin confirmation — submitted 2026-12-23 12:40 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `splitting_fields_solvable_kernels_abelian_surfaces_v3_frozen.pdf.ots` certifies `splitting_fields_solvable_kernels_abelian_surfaces_v3_frozen.pdf` (SHA-256 `02f3e668249fad64234e635b037818a0e67ab21fdb573c9c6aa0f5dd98805889`) — **Pending Bitcoin confirmation — submitted 2026-12-23 12:40 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25566214
- **GitHub:** https://github.com/david44hello/paper_splitting-fields-solvable-kernels-abelian-surfaces/tree/v3
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25566214`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Wayback Machine** (`https://github.com/david44hello/paper_splitting-fields-solvable-kernels-abelian-surfaces/tree/v3`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_splitting-fields-solvable-kernels-abelian-surfaces`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_splitting-fields-solvable-kernels-abelian-surfaces (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `splitting_fields_solvable_kernels_abelian_surfaces_v3_frozen.pdf` and `splitting_fields_solvable_kernels_abelian_surfaces_v3_frozen.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
