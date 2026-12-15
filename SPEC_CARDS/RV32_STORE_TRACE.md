# Symbolic byte-store traces

**Recognized programs.** `RV32StoreTrace.scan` starts with symbolic input
registers and decodes the fetch image. It accepts scalar assignments to
ABI temporaries, equality branches, byte stores and a final `jr ra` or
`jalr zero, ra, 0`. Scalar expressions reuse `RV32Scalar.symbolic`. Wrong
fuel, extra or missing branch choices, unsupported control flow, reads,
spills and writes to saved registers fail closed. Choices denote equality,
not whether the branch is taken. Register zero reads as zero.

**Theorem.** `loaded_trace` takes a successful scan, loaded bytes, the
truth of the reconstructed comparisons and permission for each computed
store. It proves exact execution for that path, ordered memory effects,
masked return, the a0 result expression and preservation of non-temporaries.
It does not establish that a single path covers all inputs. It does not
require a supplied final state or assume the computed stores are correct.

**Coverage.** `Quad.check` compares all 16 Boolean combinations to a
four-request plan, including infeasible combinations. A separate base check
must succeed. `Lane.test_holds` derives the actual choices from the unsigned
offsets and power-of-two extent, and `Lane.apply_effect` connects each
resolved write to the source policy. `Quad.loaded` needs no path assumption.
`bigEndianPlan` handles modular offsets, including wraparound and partial
updates. The plan fixes the shape of the guard expressions and the cost per
combination, not instruction locations. Other equivalent encodings may fail.

**Independent replay.** `python3 -B scripts/check_rv32_buffers.py --packet --mutations`
rebuilds ordinary and reduced Lean packet entries using the flat buffer
adapter. `header_correct` covers arbitrary represented packets of at least
four bytes, channel and sequence words. Only positions 0 and 3 need write
access; all other memory is unchanged. The packet uses no guard, arena or
flag. The signer checkout runs `python3 -B scripts/check_arena_word.py`
for the distinct mixed-width four-store example. Both use `loaded_trace`.

**Limits.** Theorems are relative to the local decoder, execution model,
loaded mapping and flat ABI. ELF extraction, loader, aliasing with instruction
memory absent a code-backing hypothesis, traps, hardware and general compiler
correctness are not proved. This is bounded execution, not a first-exit proof.
