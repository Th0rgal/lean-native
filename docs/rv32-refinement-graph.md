# RV32 refinement graph

## Register-only word functions

`RV32Words.Validated` binds a curried Lean function to one through eight
consecutive argument registers. `rv32_words` checks the linked leaf and
proves its inferred expression equals that source on every register file.
`Bounded.firstExit` transports the result to loaded execution, including
the unchanged memory, register frame and all pre-return fetches. See the
[word spec card](../SPEC_CARDS/RV32_WORDS.md) for scope and replay.

## Checked arena with paired RV32 registers

`RV32PairSource.Recurrence.represents` connects descending `USize` copy and
XOR on one mutable array to `RV32WriteLoop.stores`, including overlap.
Separately, `RV32PairWindow.loaded_run` and `indices` validate the index
calculation in first and steady iterations. `RV32PairPrologue.first_window`
starts at ABI entry and `empty` covers zero through return. `RV32PairIteration.linked`
joins the recurrence to the checked memory operations, back edges and
masked return for all bounded counts. Its four instances use a separate
flat-arena test ELF. They do not establish heap or firmware equivalence.
See the [paired arena spec card](../SPEC_CARDS/RV32_PAIR_ARENA.md).

At `68c5de6`, the longest compiler proofs start with an LNIR0 evaluation and end with execution in the project's LLVM subset. The neighboring repositories supply a second graph starting at selected linked bytes. Joining them requires identifying the emitted program, its target ABI and runtime, and its behavior after LLVM optimization and linking. The journal selector already has a shorter, direct proof from loaded bytes to a Lean function.

## Source to LLVM at the audit revision

| Edge | Implementation and evidence | Obligation at the next boundary |
|---|---|---|
| Lean definition → impure LCNF | `LeanNative/Driver/BuildExe.lean` uses `withElaboratedFile` and `classifyAndEmitSource` calls `ingestLocalImpureModule`. The inputs to the ingest proofs are compiler declarations. | Trust Lean elaboration, compilation to impure LCNF, and selection of the intended declaration and entry arguments. |
| Impure LCNF → LNIR0 | `lowerImpureDecl` performs translation. In `Proofs/Ingest/IngestCert.lean`, `validateDecl_unique` and `ingest_validated_unique` establish uniqueness of the accepted output. `inc64_validates` and `inc64_tampered_op_rejected` exercise a concrete declaration. `loweredInc64_omni_sound` specifies its target computation. | Uniqueness alone supplies no source evaluation to transport. The semantic ingest theorem is on a separate PR. |
| LNIR0 → optimized LNIR0 | `Proofs/Passes/PipelineRefines.lean` identifies the actual composition in `optimizeModule_fst`: InlineCases, UnboxScalarTuple, PerceusReuse, WordPeephole. `optimizeModule_refines` composes their module refinements given external rename/normalization properties, inline refinement and intermediate `LocalUnique`. `optimizeModule_refines_witness` discharges these for one module with an actual reuse. | Instantiate admission, external behavior and ownership on the application module. A successful driver invocation supplies no such derivation. |
| Optimized declarations → modeled LLVM execution | `pipeline_lower_sim`, `pipeline_lower_sim_decl` and `pipeline_lower_sim_fn` in `Proofs/Lowering/PipeLower*.lean` compose the checked scalar fragment. `lower_sim_call_closed` handles checked calls. `ObjRel.pipeline_lower_sim_fn_obj_mem` gives a memory-related result for a checked object-function closure, with `ObjShims`, related arguments and heap, an allocation bound and observation/admission premises. | Establish the fragment check on the actual entry closure and provide a runtime implementing its oracle, representation, allocation and call assumptions at ILP32. |
| LLVM AST → textual IR | `lowerModuleChecked_parse_pp` and `lowerDeclChecked_parse_pp` prove round trips through the project's parser. The file-taking `emit-llvm` branch in `Driver/Main.lean` calls `classifyAndEmitSource` in hybrid mode and `ExtAttrs.emitModuleLLVMExtAttr?`. The latter path includes target-specific ABI attributes. | Identify the classified cone and annotated text with the proved module. A parse round trip gives syntax equality within the local grammar. LLVM parsing, target layout and code generation introduce further semantics. |
| IR → executable | Hosted `buildExecutableFromClassified` invokes clang, compiles runtime bitcode, can strip overridden stock C definitions, then links objects. `TargetArch` includes riscv64 and has no RV32 constructor. Unknown CLI architecture strings in `emit-llvm` fall back to the host default. Separately, `EmbeddedArch.riscv32imac` defines a triple and layout. `isFreestandingModule` checks headers, externs, internal call names and instructions. `isFreestandingModule_triple` projects the triple check. | The embedded predicate supplies neither an RV32 lowering simulation nor correctness of register allocation, instruction selection, relocation, startup or the linker. |

### PR 228

GitHub reported **open, draft, unmerged**, head `9e00ad2e8eea190a9215c242c30cc554b23fec0c`. The head implementation is ahead of the PR description's unchecked induction item. In `Proofs/Ingest/IngestSoundness.lean`, `ingest_sound` takes `FapLocalSim` and `FapExtSim`. In `IngestSoundFinal.lean`, `ingest_sound_final` removes those two premises. From `LCNFEval` it obtains target argument binding and `OmniEval` preserving the postcondition. It still requires `ProgInFragment`, `progSimFrag`, `ExtResultsConform`, `OracleAgree`, `ShimAgree`, successful ingestion and lowering, mangling injectivity and conforming inputs. Applying this to a firmware entry would require those witnesses and a matching target program. [PR 228](https://github.com/Th0rgal/lean-native/pull/228)

## Reusable byte semantics at 1a85a36 (PRs 231 through 240)

* `LeanNative.RV32Leaf.decode16`, `decode32`, `fetchInst`, `execute`, `step` and `run` implement a mixed-width instruction subset. `Loaded` binds bytes to the supplied fetch map. `RV32Leaf.validate` derives a two-instruction leaf return from a checked encoding and aligned, loaded code. `branch_step`, `signedBranch_step`, `equality_step` and `run_append` support larger paths.
* `RV32Word.load_store` and `store_other` describe byte-level word updates. `RV32Spill.validate` checks a sequence of stack saves. `RV32Block.validate` takes a successful instruction check and stack permissions and proves the precise final PC, folded register updates and unchanged data for its assignment sequence. These are parameterized validators. The corresponding `Proofs/RV32*` witnesses and mutants exercise particular encodings.
* `RV32Memory.run_frame` and `run_widen`, plus `mappedRun_frame` and `mappedRun_widen` for mapped reads, transport successful executions across frame or permission boundaries. They support composing checked slices. They require a successful run and do not establish termination, complete decoding or a relation from LLVM values to machine state.

## LeanKey at 9a79bae

| Evidence | Claim supported |
|---|---|
| Application proof | `verification/UpstreamRelease.lean: release_verified` derives a 5646-byte reply, agreement with upstream signing and successful upstream verification under its release and oracle assumptions. Its reply is computed by `completeDemo` on a Lean buffer. |
| Actual production of fixture bytes | `plugins/bao1x/offline/run.sh` invokes the neighboring `emit-llvm` on eleven Fast modules, rewrites symbol prefixes, removes triple/layout, and feeds the IR to clang-18 for rv32imac/ilp32. It links arena bitcode, internalizes and eliminates globals, compiles at O3, wraps memset and links `chain.elf` at entry `l_LeanKey_Fast_chainF___redArg`. `adapter.sh` adds assembly startup and C device, USB and journal objects. These edits, external tools and shims are trust boundaries. Symbol, relocation and stack-report checks are artifact checks. The legacy `scripts/build_rv32.sh` has a different BootSelfTest/wasm32 retargeting path. |
| Linked-function proof | `scripts/validate_rv32_target.py` extracts `l_LeanKey_Fast_Journal_target` from the linked ELF, checking ELF32 RISC-V identity and executable segment mapping. `verification/RV32Target.lean: target_refines` proves that valid loaded SLTU/return bytes return `target (state.read 10) (state.read 11)` for arbitrary registers at an aligned PC. Extraction and mapping connect a particular artifact to the theorem's premises. |
| Larger machine slices | `verification/RV32Complete.lean` proves `LeanKey.Machine.Frame.refusal`, `dispatch` and `handoff`. The positive handoff reaches `finishPC`, preserves the specified ABI and represented arena, and proves conformance for a **Lean call to** `Fast.finishDemo` on the resulting registers. Its premises include layout, permissions, stack separation, representation, pointer and coherence. Continuing the actual machine from that PC through the entire signer and device release is a separate execution obligation. |
| Execution tests | `record.py` runs selected records with Unicorn. `layout.py` checks startup and adapter paths with hooks. `live_rv32.py` pins ELF and payload hashes and provides synthetic USB, button, crypto and media behavior. QEMU harnesses exercise linked programs. Agreement on fixtures and known answers gives regression evidence for those paths and environments. |

## Sail and the last edge

`verification/rv32-sail` interprets the generated RV32D register effects
for a subset of word operations. `Runs.deterministic` and `Runs.bind`
give uniqueness and composition for this register-only relation.
`RV32Sail.linked` takes `RV32Words.Validated` and a decidable coverage
check to `BodyResult`: the local scanner selects the generated actions,
which produce the source result and match the local pre-return register
file. `linked_clock` also composes the generated four-byte advance and
`tick_pc` around every body action. `linked_return` checks the final JALR
and composes its generated effects under an explicit Zca/Zicfilp profile,
matching the loaded local execution through the masked return. `linked_decoded`
checks the generated ordered decoder prefix through SUB on the entire
symbol and runs the resulting instructions, for any word-dependent fallback.
`linked_fetched` uses the current PC register to fetch each word through
an arbitrary loaded static map, including the return. Nine linked leaves
replay without individual instruction proofs. The
[spec card](../SPEC_CARDS/RV32_SAIL_WORDS.md) records the extension assumptions,
trusted extraction and missing architectural memory and full-machine correspondence.

The pinned compiler's `verification/sail-riscv-bridge/SailRiscvBridge/Bisimulation.lean` contains substantive RV64 results, including `rv64_xlen_params`, `riscvDivU64Spec_bisim_sail` and `rv64PtWalkSv39_bisim_sail`. Their width and machine configuration matter. LeanKey separately checks generated RV32D sources and a pinned Sail library in `scripts/check_sail_values.sh`, extracts a fragment, and checks `verification/SailValues.lean`. Examples include `clw_fields`, `clw_expansion`, `mul_high`, `jal_effect`, `signed_effect` and `return_effect`. For example, `jal_effect` abstracts the jump action as a parameter.

The missing compositional edge is a state relation under which each supported byte fetch, decode and step of `RV32Memory.run` agrees with the configured Sail machine, including memory permissions, faults, control transfers and platform effects, followed by iteration over the linked entry's execution. Field equalities, value lemmas and instruction effects discharge pieces of that obligation. Neither the RV64 bridge nor an emulator trace supplies the RV32 run theorem. Startup mapping, interrupts, MMIO and device behavior would also need explicit platform assumptions to carry a Sail result to a board.

The audit above is a source and PR-head inspection, not a replay of every cited result.

## Direct validation path

```text
kernel definition -----------------> automatic all-input expression equality
      |                                                  |
      | untrusted emit-llvm / clang / lld                 |
      v                                                  v
linked ELF -> extracted RX symbol -> inferImage -> source_correct -> RV32Memory.run
                   trusted binding     |                               |
                                  RV32Block.validate              Sail gap
```

The [scalar checker](../SPEC_CARDS/RV32_SCALAR.md) bypasses the compiler-pass
proof obligations for accepted symbols. It does not erase those gaps from the
general pipeline. An incorrect optimization can cause rejection; it cannot
justify the separate kernel equality to the named source definition.

`RV32Scalar.branch_source_correct` extends this path to an unsigned entry
branch. `checkDecision` rechecks both inferred expressions, and `branch_correct`
combines their executions with path-dependent step counts. `Refines.loaded`
transfers each leaf to the surrounding fetch map. Minimum and maximum use a
shared return; absolute difference uses separate arithmetic and return paths.

`Bounded.prepend` and `prefix_source_correct` handle computed predicates and
operands, including a copied temporary, modular addition and XOR in `mixedMax`.
`Bounded.loaded` transfers the whole bounded execution into surrounding code.
`BoundedImplements.place` adds nonwrapping placement, an explicit `Loaded`
witness, instruction-width tags for non-RVC symbols, and architectural
register reads with an aligned caller return. These checks do not prove the
ELF parser, ISA extension availability, or trap-free execution on silicon.

The [byte-transfer checker](../SPEC_CARDS/RV32_BYTE_COPY.md) establishes the
two-step `RV32ByteCopy.infer_correct` rule, including denied accesses.
`RV32CopyRange.copy_separate` composes pairs through return under split permissions;
`checkCopy_loaded` transports validation to surrounding code. `RV32Buffers.placed_correct`
joins this execution to a named Lean `ByteArray` prefix copy via `Copies`, retaining
the exact nonwrapping RV32IM extent. `Implements.protected_run` adds protected code
and exact aligned return. These are flat pointers, not managed Lean objects.
`Placed.failure` characterizes permission denial without claiming atomicity.

For read-only [XOR checksums](../SPEC_CARDS/RV32_CHECKSUM.md), `RV32ReadLoaded.step_loaded`
and `RV32Checksum.Tracks.write` connect interleaved byte reads and XORs to symbolic
offset lists. `covers_correct` removes operand-order and association dependence;
`scan_correct` and `source_correct` lift this to the actual Lean definition and
the exact loaded RV32IM symbol. `Placed.prefixExecution` requires only the
represented prefix. `checksum_failure` characterizes all denied checksum
executions by unreadable offsets, independently of the payload.

For [computed byte stores](../SPEC_CARDS/RV32_XOR.md), `MappedPrefix.extend`
supplies the same frame rule to copies and computed results. `RV32Transform.scan_correct`
combines register tracking, validated loads and stores, and ordered destination
updates for a plan of XOR expressions. `RV32Xor.source_correct` instantiates the
plan for an in-place destination and disjoint source. `RV32Permissions.run_loaded`
transfers successful isolated executions including memory effects, yielding
`RV32Checksum.Placed.firstExit` and `RV32Xor.Placed.firstExit` for external links.
`RV32Xor.xor_failure` characterizes permission failures for checked in-place
XOR, including cases with earlier successful writes.

For [variable-length byte folds](../SPEC_CARDS/RV32_FOLD_BYTES.md),
`RV32FoldBytes.source_correct` combines source recurrence equations and
checked linked instructions. Induction over a dynamic count relates each
descending load to `ByteArray.get` and preserves all memory. `sumBytes` and
`xorBytes` share the validator with `mulBytes` and `commutedSum` at both
original and reduced entries. This
read-only loop uses a flat index ABI, not the managed runtime.

`counted_source_correct` covers tail-recursive UInt32 folds compiled into
zero-guarded countdown loops. `counted_run` uses induction on the remaining
counter, not a per-iteration certificate. `foldDown` and `hashDown` exercise
different arithmetic and different scheduling of the counter decrement.
`prefixed_counted_correct` composes a validated scalar preheader with this
loop body. `seededFold` and `boundedHash` exercise initialization of both
the accumulator and the trip count in RV32IM and RV32IMC.

For [direct calls](../SPEC_CARDS/RV32_CALL.md), `RV32Call.source_correct`
composes a separately validated scalar callee's `Placed.firstExit` with a
checked caller frame, resolved JAL, immediate adjustment and reload. The same
two-module replay verifies both `tagged` and `adjusted` from linked bytes.
`RV32Call.nested_correct` lifts the frame proof to finite direct-call chains
over a common mapping, with an explicit stack bound and preservation outside
the stack. The three-module `--nested` replay checks both two-hop paths and
the protected-stack fixture. `Nested.firstExit` proves the first exit from
the union of sections for an external link; `Nested.unique` excludes different
source results under a feasible stack and link. Shared backing requires
non-writable executable bytes.

Dynamic writes: `RV32WriteLoop.Recurrence.result` specifies all output bytes;
`stores_correct` and `stores_frame` connect separated buffers to descending
stores. `bodyCheck` implies `BodyStep` by `iteration`, not by assumption.
`run_isolated` inducts over the register count. `source_correct` uses
`RV32Permissions.run_loaded` to transfer execution to a loaded image.
`run_agrees` transfers restricted runs including failure; `write_failure`
characterizes access denial and `partial_run` tracks already committed stores.
`Placed.prefix_execution` removes unused suffix mapping requirements.
`RV32ArenaViews.extract_represents` and `separate_intervals` instantiate the
loaded execution theorem on two views of one allocation. `splice_represents`
reconstructs that allocation in `Placed.arena_execution`; `Recurrence.arena_result`
states the size and each byte without referring to machine execution. These
are interior-pointer kernels, not a proof of checked base-plus-index access. See
[the dynamic write contract](../SPEC_CARDS/RV32_WRITE_LOOP.md).

Checked arena entry points are a separate edge. `RV32ArenaGuard.index_test`
and `checked_run` prove the base and unsigned double-word bounds guard.
`validate_correct` checks the remainder of two linked helper schedules;
`Placed.uget` and `Placed.uset` recover Lean byte-array operations. See
[the checked access contract](../SPEC_CARDS/RV32_ARENA_ACCESS.md). The
interior-pointer loop and the checked helper proofs do not compose by
substitution: the inlined caller's data flow still needs validation.

`RV32ArenaGuard.lookup_correct` handles the compressed, inlined checked
lookup schedule directly. A represented power-of-two array, its base in a0
and any UInt32 offset in a1 give the Lean `lookup` result, including fallback
with no data permission outside the array. `RV32ArenaGuard.update_correct`
checks the dual schedule that redirects invalid writes to an in-bounds flag.
Both `Placed.uset` and this inlined variant use `put_set` to connect one
flat-memory update to a Lean array and its frame. Neither entry proof covers
loops containing reordered operations or arbitrary allocation layouts.

`RV32ForwardBytes.Kernel.forward_represents` supplies the source side for
ascending copies. Its obligations are the source recursion equation and
the effect of an in-bounds byte step on a projected array. For arbitrary
starting index and bounded ranges, the final array is represented by
`forward` on flat memory. Reads see prior writes even when ranges overlap;
this is not snapshot copy. `forward_frame` preserves addresses outside the
visited destinations. `RV32ForwardBytes.Kernel.loaded_entry` now proves
the [peeled mixed-width schedule](../SPEC_CARDS/RV32_FORWARD_BYTES.md)
implements `forward`. `stage_run` and `peel_run` handle the first byte;
`setup_run` establishes the shifted cursor used by `body_run`. The machine
proof begins at the symbol entry, not at an assumed loop invariant. This
does not validate the outer caller's range checks or off-path error code.

`RV32RangeGuard.accepts_iff` separately proves that the subtraction-based
guard checks both natural sums without wrapping. `guard_run` establishes
the exact dispatch state. [Checked early exits](../SPEC_CARDS/RV32_RANGE_GUARD.md)
cover rejected inputs and accepted empty ranges. `Kernel.loaded_pair_entry`
handles the inlined nonempty loop, deriving the cursor from ABI arguments
and reusing `iterate_forward` with independent advancing offsets. The
application combines both checks on one link. `checkPair_loaded` and
`pair_failure` characterize permission denial inside the paired body.
`pair_denied` locates the first failed access and exact committed prefix,
not an atomic rollback or a trap handler. `loaded_pair_failure` lifts the
iff to nonempty bounded copies from ABI entry. `loaded_pair_first` and
`loaded_pair_later` distinguish the peeled byte from later accesses,
derive the exact prefix memory and show the next loaded step fails.
`loaded_pair_failure_frame` extracts that stopped state without a supplied
denial witness and frames all bytes outside the destination interval.
Separately, `RV32PairIndex`
proves arithmetic for 64-bit indices held in two RV32 registers, including
carry, borrow and guarded address calculation. These arithmetic facts do
not by themselves check an instruction window.

`RV32CheckedStores.Kernel.stream_represents` relates arbitrary ordered
sequences of checked byte requests on a projected Lean buffer to flat memory.
Each invalid request writes the configured marker at a valid flag offset.
`Policy.frame` excludes only the resolved targets. A later valid request
can overwrite the flag. `bigEndian` is one four-request instance with
modular UInt32 offsets. This is a source theorem, not an instruction validator.

`RV32StoreTrace.loaded_trace` [reconstructs guarded store traces](../SPEC_CARDS/RV32_STORE_TRACE.md)
from linked bytes, not a per-address schedule. `Quad.loaded` checks every
outcome of four independent bounds tests and an ABI base comparison.
`loaded_fields` uses the same scanner for two arbitrary sparse stores in
the independent `RV32Packet.header` example. The scanner derives the return
expression, ordered effects and comparisons, preserving non-temporary registers.
For descending disjoint copies and XOR, `ArenaRecurrence.eq_arenaResult`
connects single-array source recursion to `Placed.arena_execution` through
the two-buffer result. It does not impose disjointness on ascending copies.

Next edges, in dependency order: joins and nested decisions;
alias-safe schedules and more general byte kernels;
general spills and argument reshuffling; immutable
data and relocation; external contracts. Measure coverage on independent word
kernels, byte copy/XOR/checksum, SHA-256, Keccak and finally the device workload.
The application supplies the cryptographic and policy specifications, not
per-function machine traversals. The physical SCE image, the older software
ELF regression proofs and these new scalar ELFs are three distinct artifacts.
