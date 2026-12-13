# Direct RV32IM calls with a saved return address

- repo: `Th0rgal/lean-native`
- sync_commit (compiler and machine baseline): `2da1c08772b706307bd0dbd9c0c8b2f1a5e6c993`
- covered_files: `LeanNative/Semantics/RV32Call.lean`, `LeanNative/Tests/RV32Calls.lean`,
  `LeanNative/Proofs/RV32Call{Images,Stack}.lean`, `scripts/check_rv32_calls.py`
  and `LeanNative/{Semantics,Tests}/RV32Nested.lean`, `LeanNative/Proofs/RV32Nested{Images,Stack}.lean`

**Replay.** Run `python3 -B scripts/check_rv32_calls.py` with the pinned Lean and
Clang, LLD and LLVM 18. Then `lake build LeanNative.Proofs.AxiomAudit` replays
the committed images and protected-stack witness. Linked ELF SHA-256:
`390c693fffb7337c2f851b45ea31fb258cb62aab76672b46c45cdb49be5ed728`.
Add `--nested` to compile three separate modules and replay the two-hop paths
`bumped → tagged → mix` and `lowered → adjusted → mix2` (ELF SHA-256
`045d756c9373507f31256c29f5d3c3993cf13b52b54906c164ff6f243ec36722`).
These hashes are for the kernel module at `50b2abd`. Before adding the loop
wrappers, `87f1654` produced `772f5f21…` and `f7626916…` with the same
certified entry addresses and instruction bytes.
The earlier package-alias builds at `1758d18` had hashes `358c0689…` and
`4e9f2e38…` respectively; removing aliases changed ELF metadata, not the
certified entry addresses or instruction bytes. `--mutations` re-extracts
seven changes per caller and one per leaf from copies of each linked ELF:
16 checks for one hop and 30 with `--nested`. The extractor separately rejects
a compressed width in each leaf and RV32E metadata.

**Source to bytes.** `emit-llvm --arch riscv64` compiles the caller and kernel
modules separately. Before emitting LLVM, the driver freshly elaborates the
import closure and runs the compiler in an isolated directory with that
closure as `build/olean`. This avoids Lake's cached test imports and package
aliases. Clang retargets to RV32IM ILP32. The validator does not assume
LLD symbol resolution or relaxation is correct: it checks each
resolved JAL destination and proves each callee against its own source.
The replay script checks module identities; cached `AxiomAudit` alone does
not rerun the source-origin guard. The driver accepts the named
caller/callee pairing as a hint and derives the adjustment from the bytes.

**Claim.** For any `Placed false` scalar callee and any caller satisfying the
pure source equation and checked frame, `RV32Call.source_correct` proves
`Implements`: a joint loading witness, disjoint symbol ranges, bounded execution
under every such mapping, exact result, aligned return, preserved non-temporaries
and exact final memory. The callee first exits into the caller's continuation.
The caller executes seven instructions in addition to the callee. It saves ra
in the top word of a 16-byte frame; `slot_bounds` proves no stack wrap and
alignment preservation. The saved word remains in memory after return.

**Nested calls.** `RV32Call.nested_correct` accepts a finite `Chain` built
from a placed scalar leaf and any number of checked caller edges. Each edge
checks the resolved destination, frame instructions and source equation.
`Nested` requires exactly `depth + 1` nonempty, word-width, aligned,
non-wrapping, pairwise disjoint sections, the first beginning at the entry.
It exhibits one fetch mapping containing all bytes. For every joint mapping,
execution has a uniform step bound and preserves all data outside the
`16 * depth` bytes below entry sp. `frame_push` proves that a child's writes
leave the parent's saved word intact. The proof needs room for the full
chain but permission only for the four bytes actually touched per frame.
`access_iff_split` characterizes the permission premise byte by byte at
`sp - 16 * index - 4 + offset`. `slotByte_eq_iff` proves non-aliasing for
distinct valid slot/offset pairs. Frame padding need not be accessible.
With `CodeBacked` on entry, the result preserves code backing; this excludes
a writable stack slot aliasing the epilogue. Without that premise, fetch
and data are separate and no unified-memory claim follows. `protected_nested`
exhibits both the premise and a successful run with only two accessible words.

**First exit.** `Nested.firstExit` additionally requires the incoming link
outside the union of all certified sections. It runs on the isolated overlay
and uses `RV32Permissions.run_extends` to transport every step to any joint
mapping. `Within.earliest` rules out an earlier exit, even if the surrounding
mapping contains extra executable bytes. `Nested.unique` proves equality of
any two certified source functions for the same entry, sections and depth,
given an aligned external link and sufficient aligned stack. `access_all`
constructs the aligned-word access witness for that proof. `wrong_source`
uses uniqueness to refute `lowered` as a specification for `bumped` bytes.

**Inputs and limits.** The incoming link is word aligned; sp is 16-byte aligned
with at least 16 bytes below it per active edge. Each saved word must be
readable and writable. `Nested` requires every nonleaf section to be 28 bytes;
`Implements` requires a nonempty width-checked callee. `wrong_outer_result`
refutes the full nested claim for a changed outer result adjustment.
Instruction fetch is separate from data; `protected_call` exhibits a nonempty
shared code backing with only the saved word accessible as data. The generic
one-edge `Implements` guarantee alone is bounded execution, not first exit.
Each edge covers a direct scalar call with unchanged arguments and one ADDI
result adjustment, not arbitrary frames, indirect calls, other spills, interrupts or
managed objects. Source interpretation, Lean kernel, host symbol extraction,
physical load mapping, memory protections and ISA fidelity remain boundaries.

**Negatives.** For each caller, Lean rejects changes to frame allocation,
spill offset, JAL destination, reload offset, deallocation and return base.
A changed result immediate is a valid instruction but fails the source equation
at zero inputs. For both leaves, changing the shift amount gives a different
machine result from the Lean definition at `(8, 0)` after four steps. These
are distinct from a proof that every rejected image is wrong.
`wrong_spill_not_implements` refutes the execution contract for a changed SW
offset, and `wrapping_callee_not_implements` rules out a wrapping layout.
`inner_spill_denied` shows four successful steps followed by failure on the
inner SW when only the outer slot is writable. `misdirected_call` rejects
the other caller as a target even though it has the same frame shape.
`wrong_inner_spill` refutes the nested execution contract itself: a changed
inner SW fails after five steps under the legitimate minimal stack permissions.
`padded_sections` and `wrong_entry` refute extraneous sections and entry mismatch.
