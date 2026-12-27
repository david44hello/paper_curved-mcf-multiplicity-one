# Cryptographic Timestamp Proof — paper_curved-mcf-multiplicity-one (v3)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_curved-mcf-multiplicity-one (v3)`
- **Proof Package Generated:** `2026-12-27 07:50:48 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `22dc99a5fd6bac00a2bbdf2958cec1410436b33aeb5aaab9686b82bfbbe47015`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-27 07:50:42 UTC** (signed by DigiCert, serial `0x8D83F2712EFA65B023C57AAC41571D1A`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-27 07:50 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `curved_mcf_multiplicity_one_v3.pdf` | 1,437,314 | `79831e3474e3d5040e47c7dd0f42f805e77c3090d5414ebceeb81fdc9a0c8cab` |
| `curved_mcf_multiplicity_one_v3.tex` | 482,450 | `eeb010c2513485e93cba90b901824b56848f56dfc8949a8be24927cff2be8d70` |
| `curved_mcf_multiplicity_one_v3_source.zip` | 235,927 | `f0ecbd99e52b0b052c481931cef465397831f0975a27a617e2e194b05743f00e` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `22dc99a5fd6bac00a2bbdf2958cec1410436b33aeb5aaab9686b82bfbbe47015`) at **`2026-12-27 07:50:42 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `curved_mcf_multiplicity_one_v3.pdf.tsr` certifies `curved_mcf_multiplicity_one_v3.pdf` (SHA-256 `79831e3474e3d5040e47c7dd0f42f805e77c3090d5414ebceeb81fdc9a0c8cab`) at **`2026-12-27 07:50:42 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `22dc99a5fd6bac00a2bbdf2958cec1410436b33aeb5aaab9686b82bfbbe47015`) — **Pending Bitcoin confirmation — submitted 2026-12-27 07:50 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `curved_mcf_multiplicity_one_v3.pdf.ots` certifies `curved_mcf_multiplicity_one_v3.pdf` (SHA-256 `79831e3474e3d5040e47c7dd0f42f805e77c3090d5414ebceeb81fdc9a0c8cab`) — **Pending Bitcoin confirmation — submitted 2026-12-27 07:50 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25679106
- **GitHub:** https://github.com/david44hello/paper_curved-mcf-multiplicity-one/tree/v3
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25679106`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_curved-mcf-multiplicity-one/tree/v3`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_curved-mcf-multiplicity-one`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_curved-mcf-multiplicity-one (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `curved_mcf_multiplicity_one_v3.pdf` and `curved_mcf_multiplicity_one_v3.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
