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

**Evidence.** Build `lake build LeanNative.Proofs.AxiomAudit` and run
`python3 -B scripts/check_arena_lookup.py` in the sibling signer checkout.
The application supplies the source equations and linked bytes. Flipping bit
zero separately at each symbol byte rejects 144 mutations and accepts 62
mutations in skipped regions. This is intentional: for bounded inputs those
bytes are not fetched. The replay also changes the first store operand and
executes an overlapping copy. The ELF digest pins the entire fixture separately.

**Limits.** No result is claimed for invalid ranges, missing permissions,
the caller's checks, alternative register allocations, traps, ELF extraction,
the loader, physical instruction/data coherence or ISA fidelity. This proof
does not imply a deployed signer or hardware security result.
