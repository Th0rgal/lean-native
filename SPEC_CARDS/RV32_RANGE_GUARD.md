# Checked two-range dispatch and early returns

**Source.** For any UInt32 capacity, source, destination and length,
`accepts_iff` equates the ordered four comparisons to both offset-plus-length
sums fitting in natural arithmetic. Offset equal to capacity is legal only
at length zero. No bound on a mathematical sum is inferred from wrapped addition.

**Acceptance.** `guard_run` checks the mixed-width instruction schedule and
branch displacements and gives the exact unchanged memory and register state
after 3, 4, 6 or 8 instructions. `checkExits` additionally checks the loaded
image layout, base reconstruction, flag position, marker, store and returns.
The ABI passes the arena in a0 and source, destination and length in a1 to a3.
The arithmetic equivalence is universal, not the instruction encoding.
The decoded capacity must fit `c.li` or `c.lui`, the byte marker must fit
`c.li` (0 through 31), and the flag uses a signed 12-bit store displacement.
The replay witnesses capacity 65536, marker 1 and displacement 646.

**Guarantee.** For a loaded mapping, rejected inputs with the expected a0 and
writable flag return after six more steps with exactly `put` at the flag.
Accepted empty ranges return after eleven total steps without data permissions.
`reject_run` and `empty_run` specify the full registers via `returned` and the
masked link PC. Neither result assumes a loop invariant or disjoint ranges.
For invalid ranges `reject_denied` proves `none` on the fifth additional
step when a0 matches and the flag is not writable. `reject_wrong_base`
reaches offset 236 in three additional steps with unchanged data. No
instruction at that destination is assumed or executed. The empty path
does not check the base and returns the input a0.

**Evidence and limits.** Run `lake build LeanNative.Proofs.AxiomAudit` and
`python3 -B scripts/check_arena_copy.py` in the sibling signer checkout.
The early-exit checker covers bytes [0,28) and [54,78), not the remaining paths. The
replay rejects bit-zero changes at each of those 52 positions and executes a
wrapped-sum example with a displaced store under restricted permissions.
Separate semantic mutants replace the length operand of each remaining-space
comparison with zero. The source witness uses offset 65536 and length
`0xffffffff`; the destination witness uses offset 65536 and length one.
The [paired entry theorem](RV32_FORWARD_BYTES.md) separately covers positive
bounded lengths. No denied-store trap, loader, instruction coherence,
physical device or authoritative ISA correspondence follows from these exits.
