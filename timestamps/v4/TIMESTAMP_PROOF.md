# Cryptographic Timestamp Proof — paper_3d-ising-ordered-magnetization (v4)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_3d-ising-ordered-magnetization (v4)`
- **Proof Package Generated:** `2026-12-22 20:50:06 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `12ba845250b2b15abf6287fba9a8087b6a98b7fda06362b71a71f3e617548a15`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-22 20:50:00 UTC** (signed by DigiCert, serial `0x4F9BADDD6B82CB453A50AEC58169F2A2`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Confirmed in Bitcoin block #981230 at 2026-12-22 21:44:16 UTC** (block hash `0000000000000000000176729c83136a5cb291a210db872196af8abd0f188cb3`; cryptographically verified merkle root)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `3d_ising_ordered_magnetization_v4.pdf` | 805,119 | `e015752938d3a533b2063427e64e890b2d103e70c79227b981e2dfe558d2f13e` |
| `3d_ising_ordered_magnetization_v4.tex` | 163,703 | `082b5d1d9641ce88bfab527f942ba23f80a904ec380916c100098c84efcb6ca4` |
| `3d_ising_ordered_magnetization_v4_source.zip` | 147,738 | `8a3a1566feb42102deacf787e8826cb17b4b344ac8f1a4e20ba7ef81f217980e` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `12ba845250b2b15abf6287fba9a8087b6a98b7fda06362b71a71f3e617548a15`) at **`2026-12-22 20:50:00 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `3d_ising_ordered_magnetization_v4.pdf.tsr` certifies `3d_ising_ordered_magnetization_v4.pdf` (SHA-256 `e015752938d3a533b2063427e64e890b2d103e70c79227b981e2dfe558d2f13e`) at **`2026-12-22 20:50:00 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `12ba845250b2b15abf6287fba9a8087b6a98b7fda06362b71a71f3e617548a15`) — **Confirmed in Bitcoin block #981230 at `2026-12-22 21:44:16 UTC`** (block `0000000000000000000176729c83136a5cb291a210db872196af8abd0f188cb3`).
- **OpenTimestamps (`.ots`):** `3d_ising_ordered_magnetization_v4.pdf.ots` certifies `3d_ising_ordered_magnetization_v4.pdf` (SHA-256 `e015752938d3a533b2063427e64e890b2d103e70c79227b981e2dfe558d2f13e`) — **Confirmed in Bitcoin block #981230 at `2026-12-22 21:44:16 UTC`** (block `0000000000000000000176729c83136a5cb291a210db872196af8abd0f188cb3`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25542439
- **GitHub:** https://github.com/david44hello/paper_3d-ising-ordered-magnetization/tree/v4
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25542439`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_3d-ising-ordered-magnetization/tree/v4`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_3d-ising-ordered-magnetization`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `3d_ising_ordered_magnetization_v4.pdf` and `3d_ising_ordered_magnetization_v4.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
