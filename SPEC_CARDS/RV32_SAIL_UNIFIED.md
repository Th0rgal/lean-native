# RV32 Sail Control Flow, Bare Data Memory, and Unified Signer Refinement

Companion to [`RV32_SAIL_WORDS.md`](RV32_SAIL_WORDS.md) covering the control-flow, Machine-mode
Bare data-memory, and unified signer refinement layers checked against the pinned generated
`Lean_RV32D` Sail model.

## Replay Gates and Extraction

All Sail replay gates share model pinning, Lean 4.36 scratch staging, and base slice compilation
through `scripts/rv32_sail_common.sh`. Control-flow and virtual-memory slices are extracted by
`scripts/extract_rv32_sail_ctrl.py` (generating `SailCtrl`) and `scripts/extract_rv32_sail_vmem.py`
(generating `SailCtrlMem`, importing `SailCtrl`). Both extractors verify every projected helper
against the generated `LeanRV32D` originals by `Kernel.isDefEq` before proofs run.

* `bash scripts/check_rv32_sail_ctrl_mem.sh /path/to/Lean_RV32D [-- command ...]` checks
  `ControlFlow` and `DataMemory` and audits all listed roots for `{propext, Quot.sound}` only,
  zero executable-cone violations, and zero patched-trigger dependencies.
* `bash scripts/check_rv32_sail_unified.sh /path/to/Lean_RV32D [--full-fetch] [-- command ...]`
  checks `SignerConfig`, `SignerUnified`, `SignerStep`, `SignerMapped`, `SignerDecode`,
  `SignerFetch`, and `SignerWindow` (plus any downstream checker command executed with
  `RV32_SAIL_PATH` set to the temporary import path).

## Control Flow and Bare Data Memory

* `ControlFlow` extends generated Sail execution proofs to 32-bit immediate ALU (`ADDI`, `SLTIU`,
  `ANDI`, `ORI`, `XORI`), upper immediates (`RISCV_LUI`, `RISCV_AUIPC`), signed and unsigned
  branches (`BEQ`, `BNE`, `BLT`, `BGE`, `BLTU`, `BGEU`, plus `btype_misaligned_rejected`), `JAL`,
  and general `JALR`.
* `DataMemory` models Machine-mode Bare data memory (`DataExec` over `SysConfig` and `DataWindow`,
  with concrete `rwDataWindow` `[0x2f000, 0x70000)`, `roSnapshotWindow` `[0x60000, 0x61000)`, and
  `rxCodeWindow` `[0x10000, 0x20000)`).
* `lbu_matches_permissions`, `sb_matches_permissions`, and `word_stack_matches_permissions` prove
  `RV32Permissions.step` from local `loadAt`, `storeAt`, `wordAt`, and `stackAt` decodes plus
  permission checks (allowing read-only PMA windows when `saving = false`) and match generated
  Sail `vmem_read`/`vmem_write` -> `translateAddr` -> `mem_read`/`mem_write_ea`/`mem_write_value`
  -> PMA/PMP/MMIO-route -> RAM with `noTriggerBefore`/`noTriggerAfter` trigger callbacks
  abstracted in `BusHooks`.
* `store_denied_readonly_snapshot`, `store_denied_rx_code`, and `misaligned_lw_sw_fault` prove
  deterministic `E_SAMO_Access_Fault` and alignment faults via `SysOnly.unique`.

## Unified Configuration and Signer Refinement

* Unified hardware configuration derives `DataMem.SysConfig` directly from the fetch configuration
  via `Bare.toSysConfig` (no separate data-side CSR snapshot), keeping `.mstatus`, `.cur_privilege`,
  `.misa`, `.senvcfg`, `.menvcfg`, `.pma_regions`, `.pmpcfg_n`, `.pmpaddr_n`, `.mhartid`, and
  `.htif_tohost_base` coherent across fetch and data accesses within each step.
* Two concrete unified `Bare.RegionConfig 0x5fff#32 0x10000#64 0x10000#64` profiles cover the
  signer lifecycle:
  * `signerCaptureConfig` (entry, capture, and E2E): `pma = [rxCodeWindow, rwDataWindow]`,
    `pmp0 = (0x9d#8, 0x5fff#32)` (`[0x10000, 0x20000)` locked NAPOT R+X, W=0),
    `pmp1 = (0x9b#8, 0xffff#32)` (`[0x00000, 0x80000)` locked NAPOT R+W, X=0).
  * `signerSealedConfig` (post-capture locked snapshot): `pma = [rxCodeWindow, rwStackArenaWindow,
    roSnapshotWindow]`, `pmp0 = (0x9d#8, 0x5fff#32)`, `pmp1 = (0x99#8, 0x181ff#32)`
    (`[0x60000, 0x61000)` locked NAPOT R-only), `pmp2 = (0x9b#8, 0xffff#32)`.
* `SignerConfig`, `SignerUnified`, `SignerStep`, `SignerMapped`, `SignerDecode`, `SignerFetch`,
  and `SignerWindow` compose C-enabled Sail fetch (`misa = 0x4014112d`), 32-bit decoding
  (`CtrlMem.decodePrefix37`, including RV32M `MUL` and `MULHU`), 16-bit RV32C decoding (`decodeCompressedPrefix` + 20 refined
  compressed forms: the 17 base compressed forms plus `C.LWSP`, `C.SWSP`, and `C.LW`), and
  Machine-mode Bare data memory into unified single-step (`SignerSail.Step`, `refine_step`,
  `refine_mappedStep`) and multi-step (`SignerSail.Retires`, `Retires.append`, `refine_run`,
  `refine_mappedRun`, `scanPCsIn`, `scanPCsIn_covered`) refinement theorems for
  `RV32Permissions.run` and `RV32Permissions.mappedRun`.
* `.rodata` word loads via `C.LW` (`compactAt` -> `.C_LW` -> `.LOAD`) rely on the `RomBacked`
  assumption (`forall a b, rom a = some b -> start.data a = b`, with every `rom` byte non-writable
  and contained in `[0x10000, 0x20000)`). Because `pmp0 = 0x9d#8` grants R+X with W=0, `RomBacked`
  is preserved across `mappedRun` steps while stores to `[0x10000, 0x20000)` fault deterministically.
* `decodePrefix37_tail` and `decodeCompressed_tail` discharge universal decoder-fallback
  independence from pure kernel checks (`sailDecode32` / `sailDecode16`). `checkSlice`,
  `checkClosedSlices`, and `closed_refine_run` verify instruction-boundary coverage and
  control-flow closure (tracking `ra` across callees preserving `x1`) over arbitrary `Fetch`
  extensions (`SubFetch`) of loaded code slices.
* Downstream signer proofs compose these theorems through `permuteRun_sail`, `squeezeRun_sail`,
  and `randomizerKeccakE2ERun_sail` to lift `CheckedRandomizerKeccak.randomizerKeccakE2ERun`
  end-to-end into `SignerSail.Retires`.

## Epistemic Boundaries

* **Proved (`kernel-checked`)**: Every listed root depends only on `{propext, Quot.sound}` with
  zero executable-cone violations and zero references to patched trigger functions. `Kernel.isDefEq`
  checks all extracted Sail slices against generated `LeanRV32D` definitions.
* **Counterexample / mutant-refuted**: `btype_misaligned_rejected`, `store_denied_fault`,
  `store_denied_readonly_snapshot`, `store_denied_rx_code`, and `misaligned_lw_sw_fault` refute
  misaligned branch targets, unauthorized writes to read-only snapshot or RX code windows, and
  misaligned 32-bit loads/stores.
* **Unchecked (caller obligations and TCB)**: `RomBacked` initial memory backing of `.rodata`
  bytes, `AllLoaded` code-slice loading into `[0x10000, 0x20000)`, platform CSR/PMP/PMA boot
  initialization matching the modeled configuration, Sail extraction scripts, and the Lean 4.36
  kernel/build toolchain.
* **Outside scope**: Non-Machine privilege levels with active Sv32 page walks, hardware debug
  triggers (`noTriggerBefore`/`noTriggerAfter` are abstracted), architectural trap delivery and
  CSR writes, interrupts, MMIO device semantics, and equivalence to Sail's `Classical.choice`
  sequential interpreter.
