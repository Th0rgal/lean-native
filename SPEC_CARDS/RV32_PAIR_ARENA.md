# Paired-register checked arena

Run `python3 -B scripts/check_rv32_pair_arena.py` with Lean 4.36 and
Clang/LLD 18. The fixture lowers `Arena.copy` and `Arena.xorBytes` with
64-bit `USize` and links an RV32IM test adapter with a 64 KiB arena at
`0x40000`. SHA-256 of the unmodified linked file:
`a55a6ebfb128e23cb7cede7b7d0f033f8c9cbed45ca9b67b89d08e57b9ca0f22`.

* Source: given a represented array and two in-bounds slices, the two
  freshly elaborated definitions satisfy `RV32PairSource.Recurrence`.
  `Recurrence.represents` proves the final array is represented after
  `RV32WriteLoop.stores`. Zero leaves memory alone. Positive lengths read
  the current memory in descending index order, not an initial snapshot.
  For example, copying two bytes from offset 1 to 0 in `[1,2,3]` yields
  `[3,3,3]`, not `[2,3,3]`. `stores_frame` protects other addresses.
* Machine: given `Loaded`, a positive paired count, both offset-plus-count
  bounds and a nonwrapping base, each accepted 17-instruction window
  advances PC by 68, preserves data and computes the exact register state.
  `indices` identifies the decremented count and both effective addresses.
  Replay checks first and steady windows, memory bodies, prologues and
  returns of ordinary and reduced symbols, with 228 targeted bit flips.
  `RV32PairPrologue.empty` returns to the masked link in three steps,
  independent of base. With positive count, a wrong base reaches the
  final word in five steps. `first_window` reaches byte offset 88 from
  valid entry in 22 steps without any data access.
* Composition: `RV32PairIteration.linked` takes the source recurrence,
  validation result, loaded bytes, represented arena, ABI arguments and
  visited permissions. It derives the iteration law rather than assuming it.
  Register a0 holds the base; a1:a2, a3:a4 and a5:a6 encode low:high halves
  of destination, source and count. Copy reads the source and writes the
  destination. XOR also reads the destination. Overlap is permitted.
  The result returns the base at the masked link, preserves non-temporaries,
  represents the source result, gives exact flat memory, preserves every
  address outside the destination, and preserves code backing if supplied.
  The instruction budget is 3 for zero; 31 (copy) or 33 (XOR) for one;
  otherwise 32 + 23(n-1) or 34 + 25(n-1), respectively.
* Limits: exact-budget return is not first exit. A permission failure is
  outside the successful execution theorem. The final word is checked as
  bytes, not executed as a trap. This is a specialized flat arena, not the
  Lean heap. Extraction, loading, ISA fidelity, the surrounding caller and
  physical deployment are not proved.
