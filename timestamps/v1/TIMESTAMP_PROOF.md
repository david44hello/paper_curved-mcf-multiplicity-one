# Cryptographic Timestamp Proof — paper_curved-mcf-multiplicity-one (v1)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_curved-mcf-multiplicity-one (v1)`
- **Proof Package Generated:** `2026-12-24 21:35:15 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `b2a49e08a5f13683c88026ea6b0acac2349926803a8ea77080a1493ac9b0a243`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-24 21:35:13 UTC** (signed by DigiCert, serial `0xDCD7D332BA54E87A354A7B9498B51826`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-24 21:35 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `curved_mcf_mult1_263A.pdf` | 1,265,988 | `6e117eaa1ee81029017c217c6767dd35b852ee3ba00882550cf183ca936c2a70` |
| `curved_mcf_mult1_263A.tex` | 460,133 | `59afb6c8919a241329799690f5f58915115add1281f129f53cb1450f3aced054` |
| `curved_mcf_mult1_263A_source.zip` | 123,907 | `441ca6327624548a31b555c8403ab1ac65ee9bcb117a9996c8efbd0f0b998265` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `b2a49e08a5f13683c88026ea6b0acac2349926803a8ea77080a1493ac9b0a243`) at **`2026-12-24 21:35:13 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `curved_mcf_mult1_263A.pdf.tsr` certifies `curved_mcf_mult1_263A.pdf` (SHA-256 `6e117eaa1ee81029017c217c6767dd35b852ee3ba00882550cf183ca936c2a70`) at **`2026-12-24 21:35:13 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `b2a49e08a5f13683c88026ea6b0acac2349926803a8ea77080a1493ac9b0a243`) — **Pending Bitcoin confirmation — submitted 2026-12-24 21:35 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `curved_mcf_mult1_263A.pdf.ots` certifies `curved_mcf_mult1_263A.pdf` (SHA-256 `6e117eaa1ee81029017c217c6767dd35b852ee3ba00882550cf183ca936c2a70`) — **Pending Bitcoin confirmation — submitted 2026-12-24 21:35 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://zenodo.org/records/25614219
- **GitHub:** https://github.com/david44hello/paper_curved-mcf-multiplicity-one/tree/v1
- **Wayback Machine** (`https://zenodo.org/records/25614219`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Wayback Machine** (`https://github.com/david44hello/paper_curved-mcf-multiplicity-one/tree/v1`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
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
