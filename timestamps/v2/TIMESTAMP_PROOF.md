# Cryptographic Timestamp Proof — paper_spanning-curves-wronskian-barrier (v2)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_spanning-curves-wronskian-barrier (v2)`
- **Proof Package Generated:** `2026-12-23 14:19:07 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `200094c3b61285f7f29259f66e20fd95354ffe994f5144c35ca196da04bae667`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 14:19:05 UTC** (signed by DigiCert, serial `0x8EFF5B2439325BC76CAFC80331734FB3`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Confirmed in Bitcoin block #981317 at 2026-12-23 15:06:02 UTC** (block hash `00000000000000000000f6f691593b5877f0e4f1554dcc3bc6882e725949902d`; cryptographically verified merkle root)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `spanning_curves_wronskian_barrier_v2_frozen.pdf` | 815,993 | `a56ffc2f151d4c966e0b8275010deb922cca05a6d4c36d42b529e8956d612516` |
| `spanning_curves_wronskian_barrier_v2_source.zip` | 47,105 | `3fb53a1736289d4923cc1ae990ddf16de324419ddb769501f063be2eee37ac12` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `200094c3b61285f7f29259f66e20fd95354ffe994f5144c35ca196da04bae667`) at **`2026-12-23 14:19:05 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `spanning_curves_wronskian_barrier_v2_frozen.pdf.tsr` certifies `spanning_curves_wronskian_barrier_v2_frozen.pdf` (SHA-256 `a56ffc2f151d4c966e0b8275010deb922cca05a6d4c36d42b529e8956d612516`) at **`2026-12-23 14:19:05 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `200094c3b61285f7f29259f66e20fd95354ffe994f5144c35ca196da04bae667`) — **Confirmed in Bitcoin block #981317 at `2026-12-23 15:06:02 UTC`** (block `00000000000000000000f6f691593b5877f0e4f1554dcc3bc6882e725949902d`).
- **OpenTimestamps (`.ots`):** `spanning_curves_wronskian_barrier_v2_frozen.pdf.ots` certifies `spanning_curves_wronskian_barrier_v2_frozen.pdf` (SHA-256 `a56ffc2f151d4c966e0b8275010deb922cca05a6d4c36d42b529e8956d612516`) — **Confirmed in Bitcoin block #981317 at `2026-12-23 15:06:02 UTC`** (block `00000000000000000000f6f691593b5877f0e4f1554dcc3bc6882e725949902d`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://zenodo.org/records/25568207
- **GitHub:** https://github.com/david44hello/paper_spanning-curves-wronskian-barrier/tree/v2
- **Wayback Machine** (`https://zenodo.org/records/25568207`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Wayback Machine** (`https://github.com/david44hello/paper_spanning-curves-wronskian-barrier/tree/v2`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_spanning-curves-wronskian-barrier`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `spanning_curves_wronskian_barrier_v2_frozen.pdf` and `spanning_curves_wronskian_barrier_v2_frozen.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
