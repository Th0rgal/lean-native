# RV32 Sail register effects

For downstream proofs, append `[--full-fetch] -- command args...` after
the model path. Only after the shared and fixture audits succeed, the
script runs this command in the caller's directory with `RV32_SAIL_PATH`
set to the temporary import path. The downstream checker must audit its
own roots. Its failure fails the gate; scratch artifacts are not retained.

Run `bash scripts/check_rv32_sail_words.sh /path/to/Lean_RV32D` with
Lean 4.36, Clang/LLD 18 and a built `lean-native` executable. Use the generated RV32D tree from the Verity Signer
`receipts/sail/README.md` replay at `9e29959`, based on sail-riscv
`f352d8b70e2ad3d0796c3771c57a42f60138057a`. Before building, the script
pins the sorted paths and hashes of 195 inputs: both Lean source trees,
their root modules, Lake configurations, manifests and toolchain files.
It also checks selected hashes individually and the Sail library revision.
It builds the model and Sail library in a fresh directory, copying the pinned
`ArchSemSequential` change into a local clone. This does not authenticate the
compiler or the separate lean-native build. For Lean 4.36 the scratch model
breaks a record update after `with` in `SdtrigConfig` and supplies the width
at five `compare_value` calls in `SdtrigControl`. Both edited hashes are
checked. The dependency walk rejects `legalize_trigger_privilege_modes` and
`match_mcontrol6` under the audited Sail roots. No trigger equivalence is claimed.
It extracts the generated `execute_RTYPE`, `execute_ITYPE`, `execute_SHIFTIOP`
and `execute_JALR` bodies. The return profile is described below. The script
exports `ELAN_TOOLCHAIN` from the repository pin before entering the model
or temporary directories and checks the active Lean version. The generated
model's own older toolchain is not the replay toolchain.

* `ports` checks the generated reads and writes for all 32 register indices
  against named Sail register effects. Zero reads as zero and ignores writes.
  `distinct` rules out aliasing between different indices.
* `Runs` interprets only pure results and unannotated reads and writes of
  mapped general registers. It specializes `Effects` to a register bank.
  Its rules consume raw free-monad constructors,
  not decoded operators or desired results. Missing effects have no rule.
  `Runs.deterministic` proves uniqueness and `Runs.bind` composes derivations.
* For arbitrary register files and operand aliases, the generated actions for
  ADD, SUB, AND, OR, XOR, ADDI, ANDI, ORI, XORI, SLLI and SRLI have the
  specified local register effects. Shifts use legal counts 0 through 31.
  `xor_chain` uses the updated state for a dependent second instruction.
  `or_not_xor` refutes the wrong operator when both inputs are one.
* `linked` reuses the inference witness in `RV32Words.Validated`. For the
  nine [word fixture](RV32_WORDS.md) symbols, the local scanner selects
  the body from the exact linked bytes. Each ADD, SUB, AND, OR, XOR, XORI
  with -1, SLLI or SRLI dispatches to a generated action. Other body
  instructions fail the coverage check. For every initial register file,
  all actions return success and produce the same registers as the local
  pre-return run, including the Lean source result in `a0`. The replay
  refutes a duplicated argument by `Runs.deterministic` and checks rejection
  of an ADDI body even though the separate ADDI action lemma exists.
* `linked_clock` adds `PC` and `nextPC` to the bank. `Cell.unique` rules
  out aliasing with each other or any integer register. For each full word
  the replay extracts the unique four-byte `nextPC` assignment from pinned
  `Step.lean`, runs the generated word action and then calls `tick_pc`.
  The local pre-return PC and registers agree for all initial pending PCs.
  `wrong_stride` refutes a two-byte advance at `0xfffffffc` by determinism.
* `linked_return` requires a checked full-width `jalr x0,x1,0` after the
  scanned body. For every initial register file with an aligned **masked**
  link, the scheduled actions retire successfully, `PC` and `nextPC` equal
  that link, and `a0` contains the source result. The same final register
  file and unchanged data follow in the local model for any fetch mapping
  those bytes. Returning to an address inside the image is not a first exit;
  the separate `Validated.firstExit` requires an aligned external link.
* `profile` supplies effect-free extension queries: `Ext_Zca` follows the
  compressed flag, `Ext_Zicfilp` is disabled, any other query raises an
  error. These are assumptions, not facts about the device. `mask_required`
  refutes retaining bit zero for link 5. Target 2 selects the alignment
  exception path without Zca and the success path with Zca. The bank cannot
  interpret the exception path's privilege read as successful retirement.
* The script parameterizes the generated jump and landing-pad bodies by
  extension lookup and the JALR body by those two functions. It uses
  constructive bit and register equality instances. Before checking proofs,
  `Kernel.isDefEq` must confirm that substituting the original lookup recovers
  `jump_to`, `update_elp_state` and the extracted `execute_JALR`. This is a
  build check, **not** evidence that the actual lookup equals `profile`.
  The original lookup depends on `sys_enable_experimental_extensions` and
  `Classical.choice`; neither enters the audited proof roots.
* `linked_decoded` additionally requires `Decoded`: for **every** word-dependent
  fallback, decoding the exact little-endian bytes returns precisely the
  scanned constructors and final JALR as a pure Sail computation. The replay
  discharges this by kernel reduction on all nine symbols. The decoder uses
  the first 19 ordered matches of generated `encdec_backwards` through SUB,
  not a switch based on the expected action. `decodeProfile` enables
  Zicbop, Zihintntl and Zihintpause. The replay checks each closed query
  by kernel definitional equality against generated `currentlyEnabled`.
  Zicfilp remains assumed disabled; other queries fail. The pinned register
  mapping has base E disabled. No general CSR correspondence follows.
  `Kernel.isDefEq` checks the two constructive register selectors and the
  whole parameterized prefix against the extracted original with ordinary
  comparisons. It does not check the extraction against a built full decoder.
* `decodedSchedule` dispatches decoded constructors, not the scanner result.
  `schedule_eq` transports the execution proof, including the masked return,
  to this computation. `DecodedResult.agree` uses deterministic effects to
  refute the original source result on the duplicated-register mutant.
  A three-byte word fails. The RV32 shift with bit 5 set falls through to
  the arbitrary tail, not necessarily an architectural illegal-instruction trap.
* `linked_fetched` checks each word separately, including the final return.
  The runner receives only fuel, a static `Fetch`, a decoder fallback and
  the compressed flag. Each iteration reads the current Sail PC, looks up
  four little-endian bytes there, decodes, prepares nextPC, executes and
  commits. Before decoding, `decodeAt` requires PC alignment (two bytes
  with Zca, four otherwise) and runs the extracted `isRVC` with the
  profiled lookup. The replay checks kernel equality when the generated
  lookup is restored. `Matches` certifies the full-width path for either
  flag. The entry alignment comes from `Validated` and is preserved by
  four-byte advances. A compressed halfword with Zca fails closed, not a
  simulated trap. The same full-width return at address 2 is rejected
  without Zca and accepted with it. Four bytes are still looked up together;
  this does not model the generated fetch transaction order.
  No instruction list or PC trace is passed to the runner. For
  every mapping satisfying `Loaded`, all nine fixtures give the same final
  state and source result as the local run. `FetchedResult.agree` uses a
  common loaded mapping and deterministic effects to refute the duplicated
  operand in `wrong_fetched`. `missing_high_byte` rules out
  successful `fetchOne` if byte three is absent, independently of fallback.
  The map is immutable and pure: no Sail memory effects, translation,
  privilege, bus faults or fetch exception handling are modeled here.
* `RV32Memory.liveRun_eq` equates recomputing the executable view from
  current data at every local mapped step with using the initial view,
  including failure, for arbitrary fuel and ROM. The fixed `allowed` mask
  grants both ordinary reads and writes; the view excludes all such bytes.
  This is a conservative local policy, not hardware permission enforcement.
  `FetchedResult.live` supplies a backing witness from the validated image
  and connects the two runs for every permitted backing, with unchanged
  final data. `missing_byte` and `writable_byte` exclude successful `fetchOne`
  if any byte is absent or writable, even with correct backing values. Only the
  local runner recomputes the view.
* `RamEffect` imports the generated `LeanRV32D.Mem`. `instructionRead`
  uses `read_kind_of_flags` with acquire, release and reservation false.
  `reserved_denied` switches on reservation and checks the resulting rejection.
  `rawRead` exposes the actual `read_ram` free-monad request at any 34-bit
  physical address. `fetchRead` proves the little-endian response round trip
  at widths 1, 2 and 4 and `Error.Exit` on denial. `serve` handles one raw
  memory effect. Its local immutable responder accepts only untagged plain
  instruction reads of 2 or 4 bytes, rejecting missing bytes and other kinds.
  `denied_high` and `wrong_kind` exercise the two rejection paths.
* `FetchedResult.ram` checks all nine functions through `ramFetched` for
  both Ziccif settings. Each live PC selects one aligned word read with
  Ziccif, otherwise a low halfword and, for full words, a high halfword
  resolved separately at PC+2. `ram_decode_eq` proves equality to `decodeAt`
  even on missing bytes. This is equality of interpreted results, not bus
  traces. `Coherent` assumes a total resolver whose physical bytes agree
  with the static view, including absence, for each aligned halfword and
  each aligned word. `split_return` checks a return crossing virtual 4096
  with noncontiguous physical halves and rejects a missing second half.
  `coherent_witness` uses periodic mirroring, not a proposed device mapping.
  The local scheduler supplies the three false flags and handles memory before
  `ClockRuns`; it does not execute generated `fetch_bytes`, translation,
  PMP, MMIO selection, architectural faults or the full generated `fetch`.
* `linked_local_ram` needs no global coherence. `AtWords` checks only
  instruction starts in the scanned body and return. `Window` asks for the
  four bytes at the addresses used by the selected schedule, resolving
  PC+2 separately only on split reads. `linked_driven` transports a reader
  that agrees at those starts without passing the starts to the runner.
  `divergent_reads` and `split_window` show why the schedule matters: the
  same aligned return succeeds with split reads but fails as a single word
  when the upper half is mapped elsewhere. No global coherent map exists
  for that example. The local result retains the same final-state claims.
* `routeQuery` is checked by `Kernel.isDefEq` against generated
  `within_mmio_readable` for all physical addresses and widths. The projection
  uses reduced region constants instead of the choice-dependent conversions.
  `routeAnswer` accepts only the expected hart ID and HTIF register reads in
  order. `routed_response` proves the RAM response with HTIF disabled when
  neither CLINT nor the signature region fully contains the request. This is
  the model's containment test, not a disjointness guarantee for straddling
  requests. `route_devices` checks both regions, the hart cutoff and HTIF.
  `htif_denied` checks local refusal, not generated device execution.
* `linked_routed` runs that selector before each RAM request in the same
  `decodeReads` schedule. All nine `*_routed` roots require HTIF disabled,
  permit any hart ID, and strengthen the local windows to exclude wrap and
  **any overlap** with either device region. `upperMap` witnesses both
  schedules by projecting the image into the second 4 GiB of the 34-bit
  address space. This is not a Baochip address map, permission check,
  physical alignment guarantee or execution of `checked_mem_read`.
* `RamSplit` checks three projected helpers against the generated functions
  by kernel definitional equality, using local constructive comparisons for
  bitvectors and integers. `Split.single` proves the generated plan yields
  one chunk of the original width, first and last index zero and stride one
  for physically aligned addresses, independent of policy and granule.
  `Split.planned_response` checks this plan before the routed 2- or 4-byte
  read. `split_denied` checks an unaligned word at `0x20002` with granule
  exponent zero: the two policies produce distinct plans, and the local
  single-chunk adapter rejects the two-halfword plan.
* `linked_schedule` transports a physical reader through the PC-driven
  runner, requiring a configuration witness, mapped bytes and agreement
  at the scanned starts. `Split.linked` runs the plan for every physical
  request in `*_planned`. The hart is arbitrary, as are the granule and
  policy returned for each address and width. `AlignedWindow` requires
  4-byte alignment on the wide path or 2-byte alignment at both resolved
  halves. `upper_aligned` witnesses both; `shifted_return` proves that a
  virtual PC of zero and correct bytes do not suffice. The same return at
  physical `0x20002` decodes via two halfwords and is refused as a single
  word with splitting enabled and granule exponent zero. This is a local
  refusal, not generated trap handling or execution of the split loop.
* `PmpSlice` re-elaborates the pinned generated `pmpLocked`, `pmpCheckRWX`
  and `pmpCheck` with constructive equality instances. `Kernel.isDefEq`
  checks each complete function against the imported original. `permits_iff`
  accepts exactly two unannotated `pmpcfg_n` reads, one `pmpaddr_n` read
  and a pure `none` result. The answers use one fixed snapshot. Subsequent
  entries are unconstrained; a search requiring more reads is refused, not
  interpreted as a Sail access fault. A locked first NAPOT entry with X set
  (`0x9c`) grants contained 2- and 4-byte instruction reads at every privilege.
  With X clear (`0x98`) even Machine mode gets `E_Fetch_Access_Fault`.
  For entry `0x81ff`, the final halfword at `0x20ffe` fits, while the
  generated PMP check alone faults on a four-byte request there.
* `Protected.linked` places the PMP check between single-chunk planning
  and MMIO selection. Each `*_protected` root uses entry `0x81ff` and
  proves the entire symbol including return fits `[0x20000, 0x21000)`.
  `flat_words` witnesses identity resolution below CLINT. The execution
  result also holds for any other resolver satisfying the selected physical
  windows, alignment, ordinary memory and first-entry containment. Hart,
  privilege, split attributes and remaining entries are arbitrary. HTIF is
  disabled. `revoked_fetch` changes only the snapshot's first config byte
  and proves refusal at the first fixture PC for either schedule, regardless
  of memory. This compares two snapshots, not a write to a locked CSR.
* `Attributes.linked` adds generated `check_pma_with_pmp_priority` before
  planning on each of the nine `*_pma` paths. The replay checks seven PMA
  projections by kernel definitional equality, including `pmaCheck` with
  unused diagnostic bindings omitted. `result_iff` requires one unannotated
  `pma_regions` read and immediate success. For `InstructionFetch ()`,
  `PBMT_PMA` and no reservation, a naturally aligned contained request
  gets `(CannotSplit, 0)` from the executable first region. This returned
  policy replaces the caller's split attributes. The witness is read-only
  executable main memory; other attributes and trailing regions can vary.
  Revoking PMA execute alone refuses either initial width. The last halfword
  fits; a crossing word misses the singleton region. A word at `0x20002`
  instead raises the model's internal misaligned-fetch error.
* `fault_priority` proves the raw continuation after a PMA exception and
  a first-entry PMP response: two config reads, one address read, then
  the PMP exception if present, otherwise the PMA exception. The linked
  reader refuses non-immediate success without simulating trap delivery.
* `Checked.linked` runs the generated `checked_mem_read` loop for all nine
  `*_checked` symbols. The replay reassembles the prefix, loop and data
  update and checks the **whole function** by `Kernel.isDefEq` with the
  generated MMIO handler plugged in. The strict result instead quantifies
  over every handler. For aligned 2- and 4-byte ordinary instruction reads,
  `enter` reduces the PMA response and split to one full-width chunk.
  `singleRead` preserves the effectful permission and device branches,
  proves the offset-zero update preserves arbitrary data and reduces the
  fuelled loop to one iteration. It does not assume pure PMP or MMIO replies.
* `bus_eq` consumes the ordered PMA, PMP, hart and disabled HTIF register
  responses and leaves the generated plain instruction RAM action with its
  result wrapper. `bits_eq` interprets that request against the physical
  bytes. `missing_high` rejects an incomplete word. `Checked.revoked` changes
  only the PMP response snapshot and obtains a returned fetch access fault
  at the requested physical address before routing or RAM.
* `MemoryRead.plain` projects `mem_read` with acquire, release and reservation
  all false. Kernel equality checks the complete plain wrapper with the
  original device handler, including omission of unused callback bindings.
  `plain_eq` removes an identity bind over arbitrary effects. `bus_eq` and
  `revoked` show that dropping metadata preserves the selected RAM action
  and the PMP fault address, respectively. All nine `*_mem_read` roots use
  `Checked.link_reader` with this outer reader and any MMIO handler.
* `Bare.transaction` starts at the projected `fetch_bytes` for any start
  PC and aligned 2/4-byte granule in the page. Machine mode reads `mstatus`,
  privilege, `misa`, privilege, `senvcfg`, `menvcfg`, `senvcfg`, privilege
  and `misa`. Supervisor and User insert `satp = 0` after both `misa`
  reads with `misa = 0x4014112d`. Stable replies give the unchanged
  effective privilege, `PBMT_PMA` and the granule zero-extended to 34 bits.
  Six more reads (PMA, first-entry PMP configuration twice, PMP addresses,
  hart and disabled HTIF) leave exactly one instruction RAM request, with
  success and denial continuations. Walk, guest, fault and device handlers
  are arbitrary. A wrong register in place of `misa` is refused by the
  local consumer, not a modeled architectural trap.
* Nine `*_bare` roots require identity resolution and mapped bytes through
  return, with a concrete Machine witness. The two schedules remain local;
  the start argument is not yet tied to generated outer PC reads. The
  default gate compares against the unedited `fetch_bytes` declaration
  extracted from pinned `Fetch.lean` with its required imports. Pass
  `--full-fetch` after the model path to require the full module instead,
  without fallback. Translation helpers are checked against imported
  originals in both modes. No multi-chunk execution, page walk, later PMP
  entry search, trap delivery, CSR initialization or installed platform
  configuration is proved.
* Separately, `Bare.wideTrace` and `Bare.splitTrace` connect the projected
  outer `fetch` to those memory transactions. `Scheduler.Runs` records
  each actual effect and its dependent reply, not just a list of addresses.
  The pinned Ziccif query returns true. Zca reads the C bit from the same
  `misa` as translation, once during alignment and again in `isRVC`.
  The aligned path reads PC seven times and requests four bytes at PC.
  The split path reads PC nine times, keeping the start PC for the second
  request at PC+2. `splitExample` backs both halves with four actual bytes
  at 0x20002, not a callback returning a preselected instruction.
* The nine `*_fetch_trace` proofs cover every four-byte group in each
  nonempty linked symbol, including return. Each independent fetch yields
  `F_Base` of the exact little-endian word from the symbol's flat image.
  The selected Machine snapshot has C enabled; this is a fetch profile,
  not a claim that the RV32IM execution proof uses that same profile.
  `ImageTraces` alone does not compose with `ClockRuns`. The default gate
  extracts `fetch` with the RVFI handler abstracted; `--full-fetch` checks
  the replugged projection against the imported original. Both check Zca,
  Ziccif, alignment and `isRVC`. Patched-trigger exclusions cover the
  generated fixture roots as well as the shared lemmas.
* `Bare.Execution` connects generated fetch to execution for each of the
  nine `*_execution` symbols. Unlike the independent C-enabled traces,
  `machineIM` fixes Machine `misa = 0x40141129`, C off for both fetch and
  return. `fetchLoaded` uses the generated alignment predicates and
  derives the RAM word from any loaded code backing. `Retires.step` takes
  its PC from the current `Machine`, checks the dependent fetch replies,
  decodes that word, then threads `ClockRuns` through preparation,
  execution and PC commit. Only the resulting state enters the next step.
  The relation requires successful retirement, not just an instruction
  count. It does not take a caller-supplied sequence of PCs or words.
* `Bare.execution` supplies an image witness, exact four-byte step count,
  result in x10, non-temporary frame, masked return and local memory-run
  agreement. `Retires.deterministic` and `Execution.agree` use the fetch
  and clock relations themselves to refute `wrong_execution` for the
  decodable wrong-register mutation. Fetch handlers and decode tails are
  universal, including explicit rejecting witnesses. This is a local
  composition rule for straight-line register kernels and aligned returns,
  not generated whole-machine `step`, platform CSR initialization, trap
  semantics, general mutable code memory or a claim about the deployed ELF.
* `Bare.refineRun` lifts any successful `RV32Permissions.run` with
  `Covered` at each reached pre-step PC to the same final PC and registers
  in `Retires fixtureConfig`, with unchanged data. The C bit is set
  (`misa = 0x4014112d`). `fetchBase` derives either one four-byte read or
  two ordered halfword reads at PC modulo four equal to two, including
  nonwrapping bounds in `[0x20000,0x21000)`. Both paths require a base
  instruction tag. They do not execute compressed instructions.
* `Covered` checks bytes, local decode, supported assignment or exact
  return, and generated decoder-prefix agreement for every fallback. It
  does not assume execution agreement. `rv32_sail_listing` checks these
  static facts for a straight-line listing ending in `jalr x0,x1,0`.
  `listedPrefix` derives coverage for every reached prefix, so
  `refineListed` needs only a certificate, loaded bytes, length bound and
  the local run. `splitCertificate` checks XOR and return at `0x20002`.
  `Execution.dual` reuses the same local result for both configurations,
  preserving the stricter four-byte return alignment. The `*_dual` roots
  check all nine register kernels.
* `CompressedExec`, `CompressedRefinement`, and `MixedCertificate` extend
  C-enabled Sail fetch/decode/execute refinement to mixed-width RV32C and
  32-bit streams over parameterized NAPOT code segments, including
  `signerCodeConfig` (`0x5fff#32`, `[0x10000, 0x20000)`). `MapsRvc` and
  `executeRvc` prove kernel agreement for all 17 compressed forms lowered
  by local RV32 decode via generated `execute_C_*` expansion and
  `prepareHalf` (`PC + 2`). `RetiresAny` retires mixed 2-byte and 4-byte
  steps deterministically (`RetiresAny.deterministic`), `refineRunAny` and
  `refineMixedListed` lift `RV32Permissions.run` runs over mixed listings,
  `signerMixedCertificate` and `signerMixedRetires` check compressed plus
  32-bit retirement in `[0x10000, 0x20000)`, and five negative controls
  (`negative_odd_pc`, `negative_signer_upper_bound`,
  `negative_pmp_signer_nonexec`, `negative_pma_nonexec`,
  `negative_pma_signer_oob`) refute odd PCs, segment bound violations, and
  revoked PMP/PMA permissions.
* `ControlFlow` and `DataMemory` (checked by `check_rv32_sail_ctrl_mem.sh`
  and `extract_rv32_sail_ctrl_mem.py`) extend generated Sail execution
  proofs to 32-bit immediate ALU (`ADDI`, `SLTIU`, `ANDI`, `ORI`, `XORI`),
  upper immediates (`RISCV_LUI`, `RISCV_AUIPC`), signed/unsigned branches
  (`BEQ`, `BNE`, `BLT`, `BGE`, `BLTU`, `BGEU`, plus
  `btype_misaligned_rejected`), `JAL`, general `JALR`, and Machine-mode
  Bare data memory (`DataExec` over `SysConfig` and `DataWindow`, with
  concrete `rwDataWindow` `[0x2f000, 0x70000)`, `roSnapshotWindow`
  `[0x60000, 0x61000)`, and `rxCodeWindow` `[0x10000, 0x20000)`).
  `lbu_matches_permissions`, `sb_matches_permissions`, and
  `word_stack_matches_permissions` prove `RV32Permissions.step` from local
  `loadAt`, `storeAt`, `wordAt`, and `stackAt` decodes plus permission
  checks (allowing read-only PMA windows when `saving = false`) and match
  generated Sail `vmem_read`/`vmem_write` -> `translateAddr` ->
  `mem_read`/`mem_write_ea`/`mem_write_value` -> PMA/PMP/MMIO-route -> RAM
  with `noTriggerBefore`/`noTriggerAfter` trigger callbacks abstracted in
  `BusHooks`. `store_denied_readonly_snapshot`, `store_denied_rx_code`, and
  `misaligned_lw_sw_fault` prove deterministic `E_SAMO_Access_Fault` and
  alignment faults via `SysOnly.unique`.   `extract_rv32_sail_ctrl_mem.py`
  also verifies `decodePrefix22` via `Kernel.isDefEq` for downstream
  unified fetch-decode-data composition; `DataMemory` itself checks
  pre-decoded `sailLoad` and `sailStore`.
* `SignerUnified`, `SignerStep`, `SignerDecode`, `SignerFetch`, and
  `SignerWindow` (checked by `check_rv32_sail_unified.sh`, supporting
  `[--full-fetch] [-- command ...]`) compose C-enabled Sail fetch
  (`Bare.signerCodeConfig`, `[0x10000, 0x20000)`, `misa = 0x4014112d`),
  32-bit (`CtrlMem.decodePrefix22`) and 16-bit RV32C
  (`decodeCompressedPrefix` + 21 kernel-checked `execute_C_*`
  expansions including `C.LWSP`, `C.SWSP`, `C.LW`, `C.SW`) decoding,
  and Machine-mode Bare data memory (`DataExec` over `signerDataConfig`
  and `signerDataWindow` `[0x2f000, 0x70000)`) into unified single-step
  (`SignerSail.Step`, `refine_step`) and multi-step
  (`SignerSail.Retires`, `Retires.append`, `refine_run`) refinement
  theorems for `RV32Permissions.run`. `decodePrefix22_tail` and
  `decodeCompressed_tail` discharge universal decoder-fallback
  independence from pure kernel checks (`sailDecode32` /
  `sailDecode16`). `checkSlice`, `checkClosedSlices`, and
  `closed_refine_run` verify instruction-boundary coverage and
  control-flow closure (tracking `ra` across callees that preserve
  `x1`) over arbitrary `Fetch` extensions (`SubFetch`) of loaded code
  slices. Scope boundaries remain identical to the underlying Sail
  fetch and Bare data-memory profiles: Machine-mode Bare translation,
  abstracted trigger hooks, no trap delivery or general CSR model.
* This is a new effect interpretation, not a proof of equivalence to
  Sail's sequential interpreter. That interpreter depends on `Classical.choice`
  here and is not imported as a proof premise. The audited roots allow only
  `propext` and `Quot.sound`. Rebuilding and resolving the generated modules,
  compatibility edits, extraction and model configuration remain trusted.
  Byte grouping, constructor dispatch and scheduling in `ClockRuns` are local. It uses the
  active-hart PC fragments, not the whole step function, interrupt logic,
  counters or general privilege checks. No general Sail fetch, decoder, trap handling,
  memory, firmware or silicon claim follows.
