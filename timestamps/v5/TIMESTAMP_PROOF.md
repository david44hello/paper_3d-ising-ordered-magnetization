# Cryptographic Timestamp Proof — paper_3d-ising-ordered-magnetization (v5)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_3d-ising-ordered-magnetization (v5)`
- **Proof Package Generated:** `2026-12-23 02:34:17 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `8c381afa027cb913215cd0a376dc68b0fbdbc1be34e042d51fdd5cdd70cc5bef`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 02:34:11 UTC** (signed by DigiCert, serial `0x24033192BAD5634348615A9670BD4E63`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 02:34 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `3d_ising_ordered_magnetization_v5_frozen.pdf` | 805,164 | `2dbe5f145d23b1c967fc89d6f3c38dba7355f2e586a789f6836f4f462832c216` |
| `3d_ising_ordered_magnetization_v5.tex` | 163,916 | `9dc69252e017ac2f9b28940aebd63de1d456ea4e037d234fbe3a2f6a0b63c483` |
| `3d_ising_ordered_magnetization_v5_source.zip` | 147,768 | `67d0fbf84a392423c6dcca8343fe83e4a2bb9298271754558e033d8481b0980d` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `8c381afa027cb913215cd0a376dc68b0fbdbc1be34e042d51fdd5cdd70cc5bef`) at **`2026-12-23 02:34:11 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `3d_ising_ordered_magnetization_v5_frozen.pdf.tsr` certifies `3d_ising_ordered_magnetization_v5_frozen.pdf` (SHA-256 `2dbe5f145d23b1c967fc89d6f3c38dba7355f2e586a789f6836f4f462832c216`) at **`2026-12-23 02:34:11 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `8c381afa027cb913215cd0a376dc68b0fbdbc1be34e042d51fdd5cdd70cc5bef`) — **Pending Bitcoin confirmation — submitted 2026-12-23 02:34 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `3d_ising_ordered_magnetization_v5_frozen.pdf.ots` certifies `3d_ising_ordered_magnetization_v5_frozen.pdf` (SHA-256 `2dbe5f145d23b1c967fc89d6f3c38dba7355f2e586a789f6836f4f462832c216`) — **Pending Bitcoin confirmation — submitted 2026-12-23 02:34 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25549398
- **GitHub:** https://github.com/david44hello/paper_3d-ising-ordered-magnetization/tree/v5
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25549398`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_3d-ising-ordered-magnetization/tree/v5`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_3d-ising-ordered-magnetization`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_3d-ising-ordered-magnetization (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `3d_ising_ordered_magnetization_v5_frozen.pdf` and `3d_ising_ordered_magnetization_v5_frozen.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
