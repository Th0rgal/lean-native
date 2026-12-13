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
  Replay checks first and steady windows of ordinary and reduced symbols,
  plus the prologues and returns, with 160 targeted bit flips in total.
  `RV32PairPrologue.empty` returns to the masked link in three steps,
  independent of base. With positive count, a wrong base reaches the
  final word in five steps. `first_window` reaches byte offset 88 from
  valid entry in 22 steps without any data access.
* Not yet composed: memory accesses, back edges and nonempty return. The
  final word is checked as bytes, not executed as a trap. The test adapter,
  extraction, loader, ISA fidelity and physical deployment are not proved.
