# `ErdosNesetrilDelta4` — 100% Quadruple-Kernel Verification (`PASS_4K_READY`)

- **Package**: `ErdosNesetrilDelta4` (`erdos-nesetril-conjecture-maximum-degree-four-lean`)
- **Verified UTC**: `2026-12-16T14:23:34Z` (total replay wall time: `7487.33s`)
- **Host**: dedicated Linux x86_64 server (Intel Xeon Platinum 8468, `nice -n 10`, `--threads 6`, `0` GPU/VRAM)
- **Toolchain**: `leanprover/lean4:v4.35.0` + `mathlib4` rev `56a005855ea17e0b0958f73ec801ae140b0a1679`
- **Source Footprint**: `158` `.lean` files, `21,756` lines, `0` forbidden constructs (`0 sorry`, `0 admit`, `0 custom axioms`, `0 native_decide`, `0 warnings`)
- **Spec-Gates & Targets**: `12/12` headline exports, `12/12` immutable native Mathlib `rfl` Spec-Gates (pinned `SpecGate.lean` SHA-256 `03e64c45e9f3b3b34e507ad4fe3bdb5b23669080fe972e0b05f61d0028539df3` untouched), `41/41` explicit audit targets (incl. `ErdosNesetrilDelta4.Audit.verified_bundle`), all `158` local `.lean` source SHA-256 digests verified byte-for-byte against `lean_audit_report.json`
- **Axioms**: `[Classical.choice, Quot.sound, propext]` ONLY
- **Root-Cause Fix Applied (No Spec/Statement Change)**: Replaced computable `trials := Search.enumeration Trial` (`|Fin 16 → Fin 20| = 20^16` elements, which caused `leanchecker` to attempt unfolding a $20^{16}$-element `Finset.sort` inside `RAM.Domain.Recorded.restore`, blowing up to `150+ GiB` RAM) with `trials := trials_exists.choose` (`Classical.choose`, already standard) in `RAMLocal.lean` + clean `generalize trials = l` in `RAMRestore.lean`. Zero change to any theorem statement, Spec-Gate, or pinned file.

## Quadruple-Kernel Results (4/4 PASS)

| Stage / Kernel | Verdict | Seconds | Details |
| :--- | :---: | ---: | :--- |
| 1. `lake --wfail build ErdosNesetrilDelta4` + `#print axioms` | **PASS** | `2.14s` *(cached incremental; full cold build ~10.5 min)* | Exit `0`, `0` warnings, `41/41` targets standard axioms only |
| 2. `leanchecker --from-export` | **PASS** | `2984.50s` | Exit `0`, `Lean default kernel accepts the solution` |
| 3. `leanchecker-paranoid --from-export` | **PASS** | `3864.60s` | Exit `0`, `Lean default kernel accepts the solution` |
| 4. Independent Rust `nanoda_bin` (stock, 6 threads) | **PASS** | `596.19s` | Exit `0`, `Checked 23681 declarations with no errors` (`0` errors) |

## Cryptographic Export & Archive Digests

- **Proof Export (`leanexport`, `16.36s`)**:
  - Declarations: `23,681` (`16,264` thm, `5,599` def, `655` ctors, `577` recs, `575` types, `4` opaque, `4` quot, `3` axiom)
  - Raw NDJSON size: `160,228,586` bytes (`3,003,580` lines)
  - Raw NDJSON SHA-256: `73586001aec4efa5843f37d7b0e98f1857b86029d367278658d84c2c58d03b63`
- **Compressed Archive (`erdos_nesetril_delta4_export.ndjson.gz`)**:
  - Size: `24,530,972` bytes
  - SHA-256: `7fe8bdb2ede6f8ba1d27417787045fe4209a76d1ed8661aac1097ff01f999d29`

## Synced Local Artifacts
- `lean/audit/lean_audit_report.json`
- `lean/audit/axioms_report.txt`
- `lean/audit/leanchecker_report.txt`
- `lean/audit/leanchecker_paranoid_report.txt`
- `lean/audit/nanoda_report.txt`
- `lean/audit/erdos_nesetril_delta4_export.ndjson.gz`
