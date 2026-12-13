# RV32IM checked arena byte access

**Claim.** `RV32ArenaGuard.validate_correct` turns a successful `checkImage`
on linked bytes into `Placed`. The check recognizes a 48-byte noncompressed
schedule, either reading or writing a byte in a nonwrapping power-of-two
region. The caller supplies the expected base, size exponent and operation.
The two address materializations must both add to that base. No source or
target execution postcondition is an input to the validator.

**ABI.** a0 is the exact base, a1 and a2 are the low and high halves of the
unsigned index, and a3 supplies the store byte. `index_test` relates OR of
the high word and shifted low word to a natural-number bound. A wrong base
reaches offset 44 in three instructions. A matching base but out-of-range
index reaches it in six. Both preserve memory with arbitrary data permissions.
The checked final word is `0xc0001073`; execution stops *before* that word.
No exception, reset or handler behavior follows.

**Success.** On any loaded mapping, an in-range access with the corresponding
permission executes eleven instructions, returning to the link with bit zero
cleared. `returned` specifies every register. `Placed.uget` and `Placed.uset`
specialize the exact execution result to a represented Lean `ByteArray` of
the expected size and a `USize` whose natural value equals the register pair.
The load returns the zero-extended byte and leaves memory unchanged. The store
returns the base and changes only the indexed byte. Fetch and data are separate.
This does not prove a compiler's argument marshalling or alias discipline.

**Control flow.** `checked_widths` derives the noncompressed width check
from `checkImage`. `Placed.accepted_control` keeps each pre-return fetch
inside the image and preserves `CodeBacked` when initially supplied.
`masked_first_exit` proves step eleven is the earliest exit if the masked
link lies outside. `first_exit` additionally requires masking to leave the
link unchanged. `rejected_control` keeps the rejection prefix inside and
ends at the mapped final word, not outside. No trap is executed.

**Outcomes.** `Placed.failure` characterizes `none` on valid inputs exactly
by denial of the required read or write. The proof uses complementary
permission maps: a successful run under both would use only register
instructions, contradicting the byte effect on two constant memories.
`uget_outcome` and `uset_outcome` expose the exact register result including
scratch registers. On denied stores the represented updated array describes
only a hypothetical write, not a returned machine. `source_rejected` and
`index_rejected` distinguish a guard rejection from permission denial.
No fault handler or trap guarantee follows from `none`.

**Replay.** `lake build LeanNative.Proofs.AxiomAudit` checks the generic
theorems. With sibling `verity-signer` and `lean-native` checkouts, run
`python3 -B ../verity-signer/scripts/check_arena_runtime.py` for two concrete
linked placements, last-byte access, denial, mutation checks and semantic
refutations of both missing high-word checks. The arena symbol is absolute;
its storage comes from the memory model, not an allocated ELF segment. That standalone
test link is not a deployed or LTO-inlined helper. The ELF extractor, loader,
hardware, traps and ISA correspondence are outside the claim.

**Inlined lookup.** `checkLookup` separately checks a 32-byte mixed-width
schedule with a UInt32 offset, shift-selected extent and compact immediate
fallback. `lookup_correct` requires a represented array and matching base.
It returns the indexed byte in eight steps with that byte readable, or the
fallback in four steps with no data permissions required. Both paths preserve
memory and registers outside a0 to a2 and return to the masked link. No
invalid-pointer behavior is claimed. `scripts/check_arena_lookup.py` in the
signer checkout instantiates the theorem on a linked Lean definition and
checks a changed fallback with data access disabled.

**Flagging store.** `checkUpdate` checks a 64-byte mixed-width schedule,
including both stores, the immediate marker and the in-range flag offset.
`update_correct` needs the represented array, base in a0 and write permission
only at the selected target. In ten steps it stores the low byte of a2 at
the offset in a1 if in range, otherwise the marker at the flag. The result
represents `update`; every other memory address and all registers except a1
and a3 are unchanged. The masked link is the final PC. This is not a claim
that the flag is reserved, sticky or checked by the caller. The same replay
also checks an adjacent-byte redirection on the out-of-range path.
