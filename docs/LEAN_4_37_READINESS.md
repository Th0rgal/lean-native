# Lean 4.37 readiness (lean-native)

Branch `chore/lean-4.37-rc2` pins `lean-toolchain` to `leanprover/lean4:v4.37.0-rc2`; no source
change was needed. Stack-wide notes: `Th0rgal/turbo-lean` `docs/LEAN_4_37_READINESS.md`.

`Lean.Compiler.LCNF` in rc2 has no constructor changes (only `LitValue.isPossibleRef` added and
`Void.nonemptyType` moved to `ST.Internal.Void.nonemptyType`), so `LCNFIngest` / `LNIR0` and
`RuntimeAbi` are unaffected.

Canary (2026-12-08, `LEAN_NUM_THREADS=2`): `LeanNative`, `lean-native`, `LeanNativeProofs`,
`LeanNativeTests` build (142 jobs, 0 warnings); `lean-native lint` (0 findings), `self-test`,
`fast-check`, the three `backend-plan` checks, `emit-llvm` + `llvm-as` and
`check_runtime_abi_sync.py` (39/39) all pass. The Wave 1 heads #16 (`f390a12`) and #17
(`ab06aed`) also build and pass `self-test` on rc2.

GA day:
1. Set `TURBO_LEAN_AUDIT_REV` in `.github/workflows/ci.yml` to a turbo-lean commit that includes
   turbo-lean#696 (`.olean` v4 support).
2. Replace `v4.37.0-rc2` with `v4.37.0` in `lean-toolchain`, run CI, merge. The bridges under
   `verification/` keep their own toolchain pins and are flipped independently.
