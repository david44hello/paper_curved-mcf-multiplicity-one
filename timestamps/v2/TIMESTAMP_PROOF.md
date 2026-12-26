# Cryptographic Timestamp Proof — paper_curved-mcf-multiplicity-one (v2)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_curved-mcf-multiplicity-one (v2)`
- **Proof Package Generated:** `2026-12-26 00:08:35 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `03b67b927ed045addba71bfc7289e3586123a6be334510c88d23fb2332f01d31`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-26 00:08:29 UTC** (signed by DigiCert, serial `0xAA4C5969D7BED4256DEAD686ABA5A16D`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Confirmed in Bitcoin block #981616 at 2026-12-26 00:24:29 UTC** (block hash `0000000000000000000072bb80767efc1bf24daceaff8d86f3b092a9ed83a1c9`; cryptographically verified merkle root)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `curved_mcf_mult1_263A.pdf` | 1,413,925 | `4424bd49147a1236afdf303c4d38a2fd3c2c4493526c49c3ee83f57f9b58c3c0` |
| `curved_mcf_mult1_263A.tex` | 482,029 | `3ea4010abbe266750164bb0ab65f9a3dc0617838ffd89d8c975ff059a6084392` |
| `curved_mcf_mult1_263A_source.zip` | 235,796 | `6fb26ec988458da7914898910674936bec1ff219f62faba62311bda0ff5a0959` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `03b67b927ed045addba71bfc7289e3586123a6be334510c88d23fb2332f01d31`) at **`2026-12-26 00:08:29 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `curved_mcf_mult1_263A.pdf.tsr` certifies `curved_mcf_mult1_263A.pdf` (SHA-256 `4424bd49147a1236afdf303c4d38a2fd3c2c4493526c49c3ee83f57f9b58c3c0`) at **`2026-12-26 00:08:29 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `03b67b927ed045addba71bfc7289e3586123a6be334510c88d23fb2332f01d31`) — **Confirmed in Bitcoin block #981616 at `2026-12-26 00:24:29 UTC`** (block `0000000000000000000072bb80767efc1bf24daceaff8d86f3b092a9ed83a1c9`).
- **OpenTimestamps (`.ots`):** `curved_mcf_mult1_263A.pdf.ots` certifies `curved_mcf_mult1_263A.pdf` (SHA-256 `4424bd49147a1236afdf303c4d38a2fd3c2c4493526c49c3ee83f57f9b58c3c0`) — **Confirmed in Bitcoin block #981616 at `2026-12-26 00:24:29 UTC`** (block `0000000000000000000072bb80767efc1bf24daceaff8d86f3b092a9ed83a1c9`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25643140
- **GitHub:** https://github.com/david44hello/paper_curved-mcf-multiplicity-one/tree/v2
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25643140`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_curved-mcf-multiplicity-one/tree/v2`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_curved-mcf-multiplicity-one`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_curved-mcf-multiplicity-one (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `curved_mcf_mult1_263A.pdf` and `curved_mcf_mult1_263A.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
