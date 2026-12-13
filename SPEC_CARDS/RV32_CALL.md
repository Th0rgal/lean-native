# Direct RV32IM calls with a saved return address

- repo: `Th0rgal/lean-native`
- sync_commit (compiler and machine baseline): `2da1c08772b706307bd0dbd9c0c8b2f1a5e6c993`
- covered_files: `LeanNative/Semantics/RV32Call.lean`, `LeanNative/Tests/RV32Calls.lean`,
  `LeanNative/Proofs/RV32Call{Images,Stack}.lean`, `scripts/check_rv32_calls.py`

**Replay.** Run `python3 -B scripts/check_rv32_calls.py` with the pinned Lean and
Clang, LLD and LLVM 18. Then `lake build LeanNative.Proofs.AxiomAudit` replays
the committed images and protected-stack witness. Initial linked ELF SHA-256:
`358c06898eb29d88d69284c4151418ecac3b32233c50c728ecb0c96cb874db6c`.

**Source to bytes.** `emit-llvm --arch riscv64` compiles the caller and kernel
modules separately. Clang retargets both to RV32IM ILP32. LLD `--defsym` binds
the package-prefixed imports to the exported kernel symbols. The validator
does not assume those bindings or relaxation are correct: it checks each
resolved JAL destination and proves each callee against its own source.
Fresh elaboration checks both module identities. The driver accepts the named
caller/callee pairing as a hint and derives the adjustment from the bytes.

**Claim.** For any `Placed false` scalar callee and any caller satisfying the
pure source equation and checked frame, `RV32Call.source_correct` proves
`Implements`: a joint loading witness, disjoint symbol ranges, bounded execution
under every such mapping, exact result, aligned return, preserved non-temporaries
and exact final memory. The callee first exits into the caller's continuation.
The caller executes seven instructions in addition to the callee. It saves ra
in the top word of a 16-byte frame; `slot_bounds` proves no stack wrap and
alignment preservation. The saved word remains in memory after return.

**Inputs and limits.** The incoming link is word aligned; sp is 16-byte aligned
with at least 16 bytes below it. The saved word must be readable and writable.
Instruction fetch is separate from data; `protected_call` exhibits a nonempty
shared code backing with only the saved word accessible as data. The generic
caller guarantee is bounded execution, not first exit of the whole call graph.
It covers one direct scalar call with unchanged arguments and one ADDI result
adjustment, not arbitrary frames, indirect calls, nested spills, interrupts or
managed objects. Source interpretation, Lean kernel, host symbol extraction,
physical load mapping, memory protections and ISA fidelity remain boundaries.

**Negatives.** For each caller, Lean rejects changes to frame allocation,
spill offset, JAL destination, reload offset, deallocation and return base.
A changed result immediate is a valid instruction but fails the source equation
at zero inputs. These are distinct from a proof that every rejected image is wrong.
