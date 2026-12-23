# Cryptographic Timestamp Proof — paper_hyperbolic-groups-abert-nikolov-cost-multiplicativity (v3)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_hyperbolic-groups-abert-nikolov-cost-multiplicativity (v3)`
- **Proof Package Generated:** `2026-12-23 16:31:51 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `b2713937ab94be2c2efa9780b1f4a232b8be0a39270542d38b07a9734aa67c6a`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 16:31:49 UTC** (signed by DigiCert, serial `0x0A6B7E8CFB71EA3BC6375213F2134226`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 16:31 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `hyperbolic_groups_abert_nikolov_cost_multiplicativity_v3_frozen.pdf` | 847,049 | `b3bf39103ee18ed7159e536369c277680839612555ddb08b870c985fce7f1eb2` |
| `hyperbolic_groups_abert_nikolov_cost_multiplicativity_v3_source.zip` | 50,999 | `c21a459ae4319ad76888f64528b658f34332ba5b346ebd03d9b7a37cbf771f6b` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `b2713937ab94be2c2efa9780b1f4a232b8be0a39270542d38b07a9734aa67c6a`) at **`2026-12-23 16:31:49 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `hyperbolic_groups_abert_nikolov_cost_multiplicativity_v3_frozen.pdf.tsr` certifies `hyperbolic_groups_abert_nikolov_cost_multiplicativity_v3_frozen.pdf` (SHA-256 `b3bf39103ee18ed7159e536369c277680839612555ddb08b870c985fce7f1eb2`) at **`2026-12-23 16:31:49 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `b2713937ab94be2c2efa9780b1f4a232b8be0a39270542d38b07a9734aa67c6a`) — **Pending Bitcoin confirmation — submitted 2026-12-23 16:31 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `hyperbolic_groups_abert_nikolov_cost_multiplicativity_v3_frozen.pdf.ots` certifies `hyperbolic_groups_abert_nikolov_cost_multiplicativity_v3_frozen.pdf` (SHA-256 `b3bf39103ee18ed7159e536369c277680839612555ddb08b870c985fce7f1eb2`) — **Pending Bitcoin confirmation — submitted 2026-12-23 16:31 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://zenodo.org/records/25572898
- **GitHub:** https://github.com/david44hello/paper_hyperbolic-groups-abert-nikolov-cost-multiplicativity/tree/v3
- **Wayback Machine** (`https://zenodo.org/records/25572898`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Wayback Machine** (`https://github.com/david44hello/paper_hyperbolic-groups-abert-nikolov-cost-multiplicativity/tree/v3`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_hyperbolic-groups-abert-nikolov-cost-multiplicativity`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_hyperbolic-groups-abert-nikolov-cost-multiplicativity (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `hyperbolic_groups_abert_nikolov_cost_multiplicativity_v3_frozen.pdf` and `hyperbolic_groups_abert_nikolov_cost_multiplicativity_v3_frozen.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
