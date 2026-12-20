# Cryptographic Timestamp Proof — paper_prevalent_3d_navier_stokes_nonuniqueness (v1)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_prevalent_3d_navier_stokes_nonuniqueness (v1)`
- **Proof Package Generated:** `2026-12-20 19:45:10 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `f536c20a039f834b8e2f143a096b9da6a9bc473db4dcf74a77d8394ff48b3fa8`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-20 19:45:08 UTC** (signed by DigiCert, serial `0xAC8EB133B2F2CA04D1CE9A088F1ACD7D`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-20 19:45 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `prevalent_3d_navier_stokes_nonuniqueness_v1.pdf` | 497,071 | `dc3cd9592ed529a1fe257242fe59d4b81af9d0246a3430ffce7d626e8fedc7aa` |
| `prevalent_3d_navier_stokes_nonuniqueness.tex` | 45,141 | `97f6aa95f3604fb23590a29ee4c971e98c5e30e602b0e95edcf0691eb5eb134e` |
| `prevalent_3d_navier_stokes_nonuniqueness_v1_source.zip` | 17,134 | `c645e2f9eff055335568ea1a7e296cab07749819d2211f0624e78711e6336a9d` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `f536c20a039f834b8e2f143a096b9da6a9bc473db4dcf74a77d8394ff48b3fa8`) at **`2026-12-20 19:45:08 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `prevalent_3d_navier_stokes_nonuniqueness_v1.pdf.tsr` certifies `prevalent_3d_navier_stokes_nonuniqueness_v1.pdf` (SHA-256 `dc3cd9592ed529a1fe257242fe59d4b81af9d0246a3430ffce7d626e8fedc7aa`) at **`2026-12-20 19:45:08 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `f536c20a039f834b8e2f143a096b9da6a9bc473db4dcf74a77d8394ff48b3fa8`) — **Pending Bitcoin confirmation — submitted 2026-12-20 19:45 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `prevalent_3d_navier_stokes_nonuniqueness_v1.pdf.ots` certifies `prevalent_3d_navier_stokes_nonuniqueness_v1.pdf` (SHA-256 `dc3cd9592ed529a1fe257242fe59d4b81af9d0246a3430ffce7d626e8fedc7aa`) — **Pending Bitcoin confirmation — submitted 2026-12-20 19:45 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25461557
- **GitHub:** https://github.com/david44hello/paper_prevalent_3d_navier_stokes_nonuniqueness/tree/v1
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25461557`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Wayback Machine** (`https://github.com/david44hello/paper_prevalent_3d_navier_stokes_nonuniqueness/tree/v1`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_prevalent_3d_navier_stokes_nonuniqueness`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_prevalent_3d_navier_stokes_nonuniqueness (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `prevalent_3d_navier_stokes_nonuniqueness_v1.pdf` and `prevalent_3d_navier_stokes_nonuniqueness_v1.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
