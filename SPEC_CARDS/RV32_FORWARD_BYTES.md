# Ascending checked byte copies

**Source.** `RV32ForwardBytes.Kernel` projects any buffer type to a Lean
`ByteArray`. Its two source obligations describe the effect of one in-bounds
read/write and the recursion equation. Neither mentions machine execution.
`Kernel.forward_represents` proves correspondence with sequential flat-memory
updates. An overlapping destination may change a later source read. This is
not a snapshot copy or a proof of disjointness.

**Acceptance.** `checkImage` checks a 206-byte RV32 mixed-width schedule
at an arbitrary aligned, nonwrapping placement. The base is reconstructed
from the checked immediates. The power-of-two extent is determined by the
shift operations. The checked path includes the early exit, peeled byte,
short return, cursor setup, bounds checks, load, store, back edge and return.
The checker is schedule-specific, not a recognizer of all equivalent loops.

**Execution.** `Kernel.loaded_entry` requires a loaded mapping, represented
buffer of that extent and a0 equal to the expected base. The other arguments
are a1 source offset, a2 destination offset, a3 length and a4 starting index.
Both offset-plus-length sums must fit the buffer as natural numbers. `Range`
requires read and write permissions only for visited source and destination
positions respectively. There is no disjointness or pre-established scratch
register invariant. For remaining count `n = max(length - index, 0)`, the
run takes 2 instructions at zero, 22 at one and `29 + 12 * (n - 1)` otherwise.
It returns to the masked link with the base in a0 and preserves all registers
except possibly x5, x6 and x11 through x17. The final memory represents the
source result and equals `forward` everywhere. `forward_frame` gives the
outside-destination frame. Instruction counts are not cycle measurements.

**Reuse.** `iterate_forward` factors out the induction. Each schedule must
prove one exact machine iteration, including the back edge or exit, byte
effect and invariant preservation. `body_run` instantiates it for the
shifted cursor above. `pair_run` instantiates it for independent source
and destination offsets and a source-end sentinel, with 11 instructions
per byte. Only x12 through x15 may change in this second body. Its entry
requires `PairCursor`; it stops before the exit jump. This is not a second
ABI-entry theorem. `scripts/check_arena_copy.py` in the signer checkout
replays the second body as part of a larger check.

**Paired body denial.** `checkPair_loaded` transports all checked decodes,
including negative decoder results at the two memory instructions, to any
fetch mapping the bytes. Given a valid cursor, bounded offsets and a nonempty
remaining range, `pair_failure` characterizes failure at the full loop budget
exactly by denial of a visited read or write. `pair_prefix` and `pair_denied`
retain the original loop sentinel and identify the committed sequential copy
before the first denied operation. After 11 steps per completed byte, a denied
read stops after five more steps at body offset 20; a denied write after a
successful read stops after seven at offset 28. No rollback or trap handler
is modeled.

**Paired entry denial.** `loaded_pair_failure` starts at the mapped symbol
with the ABI base pointer, natural bounds on both offset sums and positive
length. No cursor, initial memory representation or access grant is assumed.
The exact return budget yields `none` iff some indexed read or write is
denied. `loaded_pair_first` stops before the first load (17 steps, offset
202) or store (21 steps, offset 216) without modifying memory. For first
denial at index `i > 0`, `loaded_pair_later` gives the sequential `forward`
effect of `i` bytes after `30 + 11 * (i - 1)` steps plus five for a read
(offset 162) or seven for a write (offset 170). Reads take priority when
both permissions fail. These are local permission semantics, not Sail traps.
`loaded_pair_failure_frame` recovers the stopped machine from full-budget
failure alone under the same placement and bounds. It gives a successful
strict prefix, a failed next step and equality at every base-relative byte
outside the destination, without a supplied failure index. `forward_interval`
also applies to nonzero initial indices and arbitrary partial lengths.

**Paired entry.** `Kernel.loaded_pair_entry` discharges `PairCursor` from
the ABI entry for nonempty bounded ranges. The initial index is zero. It
checks the four range comparisons, peeled byte, single-byte return, cursor
setup, paired loop, exit jump and return. It uses the same source equations,
`Range`, memory frame and `CallerFrame` as the shifted schedule. Execution
takes 27 instructions for one byte and `32 + 11 * (length - 1)` for longer
copies. The placement checker does not require the other paths to be
correct. The sibling `linked_all` combines this with `checkExits` on the
same symbol for the error and zero cases. No proof transfers between links.

**Evidence.** Build `lake build LeanNative.Proofs.AxiomAudit` and run
`python3 -B scripts/check_arena_lookup.py` in the sibling signer checkout.
The application supplies the source equations and linked bytes. Flipping bit
zero separately at each symbol byte rejects 144 mutations and accepts 62
mutations in skipped regions. This is intentional: for bounded inputs those
bytes are not fetched. The replay also changes the first store operand and
executes an overlapping copy. The ELF digest pins the entire fixture separately.

**Limits.** No general entry result is claimed for invalid ranges, missing permissions,
the caller's checks, alternative register allocations, traps, ELF extraction,
the loader, physical instruction/data coherence or ISA fidelity. This proof
does not imply a deployed signer or hardware security result.
