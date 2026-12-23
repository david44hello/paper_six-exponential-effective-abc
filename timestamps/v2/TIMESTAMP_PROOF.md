# Cryptographic Timestamp Proof — paper_six-exponential-effective-abc (v2)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_six-exponential-effective-abc (v2)`
- **Proof Package Generated:** `2026-12-23 14:19:29 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `0c729d5a17ab5f16623c1fc5f26536b7d70a85ce717fa187a235d4d094f33ddb`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 14:19:27 UTC** (signed by DigiCert, serial `0xA0D3B417BF1305AE8888E66108AFAFAE`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 14:19 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `six_exponential_effective_abc_v2_frozen.pdf` | 748,807 | `f6fe8cab5e0d37385c96b147023b7cd53db94e046c21cfa81ae107d75894280b` |
| `six_exponential_effective_abc_v2_source.zip` | 33,329 | `55470b7d44c103de273848574de2af900ebb4b93d1ac57bb095096028e33f625` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `0c729d5a17ab5f16623c1fc5f26536b7d70a85ce717fa187a235d4d094f33ddb`) at **`2026-12-23 14:19:27 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `six_exponential_effective_abc_v2_frozen.pdf.tsr` certifies `six_exponential_effective_abc_v2_frozen.pdf` (SHA-256 `f6fe8cab5e0d37385c96b147023b7cd53db94e046c21cfa81ae107d75894280b`) at **`2026-12-23 14:19:27 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `0c729d5a17ab5f16623c1fc5f26536b7d70a85ce717fa187a235d4d094f33ddb`) — **Pending Bitcoin confirmation — submitted 2026-12-23 14:19 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `six_exponential_effective_abc_v2_frozen.pdf.ots` certifies `six_exponential_effective_abc_v2_frozen.pdf` (SHA-256 `f6fe8cab5e0d37385c96b147023b7cd53db94e046c21cfa81ae107d75894280b`) — **Pending Bitcoin confirmation — submitted 2026-12-23 14:19 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://zenodo.org/records/25568319
- **GitHub:** https://github.com/david44hello/paper_six-exponential-effective-abc/tree/v2
- **Wayback Machine** (`https://zenodo.org/records/25568319`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Wayback Machine** (`https://github.com/david44hello/paper_six-exponential-effective-abc/tree/v2`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_six-exponential-effective-abc`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `six_exponential_effective_abc_v2_frozen.pdf` and `six_exponential_effective_abc_v2_frozen.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
