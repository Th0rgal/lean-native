# RV32 leaf translation validation

**Question.** Given six executable bytes, does this leaf compute a specified
register operation in `a0`, preserve every other register, and return via `ra`?

**Kernel-checked.** `LeanNative.RV32Leaf.validate` takes a `Valid` certificate
for a concrete `Code`, an aligned PC and `Loaded` byte facts. It derives
`Returns` by fetching two instructions from an arbitrary immutable byte map,
decoding their fields and running the register/PC transitions. The supported
shape is an RV32I `ADD`, `SUB`, `SLTU`, `XOR`, `OR`, `AND`, `SLL`, `SRL` or
an RV32M `MUL` or `MULHU` (where supported by the target) into x10 followed
by Zca `C.JR x1`. The returned PC has bit zero cleared. Unsupported instructions
or missing bytes yield no transition, not a successful no-op. No data memory
or stack access is present in this fragment.

**Use.** Construct `Code` from the linked function, prove `Valid` with
`decide +kernel`, then prove `Op.eval` equals the source function for all ABI
inputs. Apply `validate`. This checks the emitted result directly; it does not
trust LLVM to preserve the operation or require disassembly as a premise.

**Paths.** For longer register-only leaves, `advance` consumes one fetched
instruction and `branch_step` additionally checks the comparison against the
current registers. `Reaches` requires successful execution for exactly the
given number of steps and a postcondition on the final state. The client must
prove both feasible outcomes, the return PC, result and register preservation.
`run_append` joins successful paths at the exact intermediate state. The model
supports BLT/BGE, BLTU/BGEU, BEQ/BNE and C.BEQZ/C.BNEZ (signed PC-relative displacement,
two-byte fallthrough for compressed branches, four otherwise), C.MV,
LUI, ADDI, C.J, non-hint C.ADDI, C.SUB, C.XOR, C.OR and C.AND. LUI uses
the same immediate-add semantics with x0 as its source. These additions do not broaden
the two-instruction `Valid` certificate. Register paths can also use C.LI,
C.LUI, C.ADD, AUIPC, JAL and JALR. JAL adds its signed 21-bit displacement
to the instruction PC and writes PC + 4 to the encoded destination. A JAL
with destination x0 preserves the entire register file. When the source and destination of JALR alias,
the target uses the old register value and the link uses the old PC plus four.
C.ADDI16SP adds a nonzero signed multiple of 16 to x2 modulo 2^32, using
instruction bits 12, 6, 5, 4:3 and 2 as immediate bits 9, 4, 6, 8:7 and 5.
Witnesses cover both endpoints, register wrap and rejection of reserved zero.

**Read-only tables.** `RV32Memory.mappedRun` extends successful `run` paths
unchanged (`lift_mapped`). The additional Zca `C.LW` case consumes four
aligned, present little-endian bytes from a separate immutable map. All four
must be outside writable RAM. Other loads still require RAM; `C.LW` from
RAM remains unsupported. The map does not authorize instruction fetch or
writes. `compact_jump` follows a loaded pointer with `C.JR`; `compact_mutants`
rejects partial, overlapping and unaligned reads and a denied store. The
caller must bind the map to actual loaded bytes and platform permissions.

**Data writes.** `RV32Memory.lift_run` preserves successful register-only paths
and all data bytes. The extended machine also decodes SB, adds the signed
12-bit displacement modulo 2^32 and checks the caller's write permission at
that address. A denied store has no successor. A successful store writes only
the low byte, leaves every other byte unchanged and advances PC by four. The
negative-offset witness checks both adjacent bytes. Changing the allowed
address or substituting a halfword store prevents completion. Separate immutable
fetch and ordinary data maps assume no code aliasing or MMIO side effects.
This does not establish that the board enforces the permission predicate.

**Unsigned byte loads.** LBU uses the same permission predicate as SB at
the base plus sign-extended 12-bit displacement modulo 2^32. It zero-extends
the selected byte without changing memory. A load targeting x0 still checks
permission. Witnesses cover displacement -1 and byte 0x80; denied accesses
and the unsupported signed LB encoding fail closed.

**Stack words.** `C.SWSP` and `C.LWSP` require word alignment and permission
on all four bytes. For these instructions the same predicate grants both read
and write access to ordinary RAM. Loads into x0 are rejected. `RV32Word.load_store`
proves little-endian reconstruction for arbitrary words; `store_other` protects
every address outside the four-byte footprint. The tests distinguish a wrong
stack offset, a missing final byte permission and a misaligned stack. The caller
must establish ABI alignment, frame separation and availability of stack space.

**RV32I word access.** `word_next` uses a full-width SW or LW with an
arbitrary base register and a signed 12-bit displacement. All four bytes
must be permitted and the address must be aligned, even for LW into x0.
`word_roundtrip` saves and reloads an arbitrary register at offset 428,
including the exact updated byte map. `word_mutants` checks the negative
offset boundary, truncated fetch, wrong width, denied bytes and misalignment.
Rejection models an unsupported transition, not a proof of trap behavior.

`RV32Spill.validate` checks a sequence of full-width SW instructions with
base x2 against an ordered list of source registers and offsets. Executing
the list leaves registers unchanged and writes the exact ordered fold of
four-byte stores. It does not assume or guarantee disjoint slots. The
two-store witness checks the final memory; mutants change the source,
offset, final fetch byte or a permission in the second word.

**Witness and counterexamples.** `LeanNative/Proofs/RV32Leaf.lean` checks
`33 b5 a5 00 82 80` with x10 = `0xffffffff` and x11 = 4. Reversing the
operands changes the result. A link-writing jump fails validation and a
missing final byte prevents completion.
The branch fixture skips or executes an increment before returning. It checks
both directions, a reversed condition and a negative displacement.

**Zca C.ANDI.** `candi_witness` checks in-place masking in x8 through x15,
including a zero mask and sign extension of a six-bit immediate. `candi_mutants`
rejects zero extension, a four-byte advance, wrong register bank, wrong quadrant
and confusion with the unsupported arithmetic shift. This extends `advance`,
not the six-byte shape accepted by `validate`.

`signedBranch_step` checks BLT/BGE using signed two’s-complement 32-bit operands.
The byte witnesses cover the signed minimum and maximum, equality, backwards
displacement, and mutations to both unsigned comparisons.

**Word arithmetic.** Register shifts use only the low five count bits.
`MUL` takes the low word, `MULHU` the high word of the unsigned product.
`XORI` and `ORI` sign-extend their 12-bit immediates for paths and blocks.
`arithmetic_witness` and `arithmetic_mutants` distinguish product halves,
signedness, masked counts, logical shifts and unsupported encoding neighbors.
The model does not detect ISA extensions or establish their availability.

**Stack reloads.** `RV32Block.validate` accepts `LW` with base x2 as well
as `C.LWSP`. Both require alignment and access to all four bytes, including
when a full-width load discards its result in x0. `mixed_reloads` checks a
word beyond the compressed range followed by a compressed load and XOR.
`reload_mutants` rejects width, offset, base, store and permission errors.

**RV32I SRLI.** `srli_fields` covers the five-bit shift amount and register
fields. `srli_invalid` checks SRAI, a reserved upper bit, an oversized input
and distinguishes SLLI from SRLI. In `srli_witness`, fetching `13 d4 04 01` at PC
`0x100` shifts x9's `0x8001abcd` into x8 as `0x8001` and advances to
`0x104`. Other traces exercise shifts 0 and 31 and x0 as source and
destination. `srli_mutant` refutes sign filling and checks rejection of
the same bytes with the SRAI selector.

**Immediate operations.** `shift_fields`, `shift_invalid` and `shift_witness`
cover SLLI, C.SLLI and C.SRLI, including compact register expansion, truncation
and PC increments. The subset rejects compressed zero shifts and C.SLLI x0
(hints, not hardware traps), and excludes RV32 shifts with bit 5 set.
`aluImm_witness` checks ANDI and SLTIU with positive and negative immediates:
sign-extend before masking or comparing unsigned. `immediate_mutants` rejects
wrong length, sign fill, zero extension and invalid opcode/width variants.

**Read-only blocks.** `RV32Block.validate` checks a list of register assignments
against immutable fetch at the actual mixed-width PCs. It rejects writes to
`sp` and requires permission and alignment for every stack reload. For all
initial register files and byte memories meeting these checks, running exactly
the list length produces the assignment fold, the computed end PC and unchanged
data. Register zero reads as zero and ignores writes. `block_witness` reloads
a word, increments it and XORs another register. `shift_witness` composes
full-width SLLI and SRLI with distinct source and destination registers.
`block_mutants` rejects the wrong shift source, direction or amount, a
changed stack offset, a truncated instruction, a stack pointer update and a
missing permission. The caller must separately prove that the fold implements
the intended source expression. No stores, branches or calls in this fragment.

**Trusted or unchecked.** The caller must connect the bytes to the executable
mapping, establish the ABI input registers and valid return address, and
exclude traps, interrupts and code changes during the call. `State` models
integer registers and PC only. The decoder and transition definitions are
handwritten, not proved equivalent to Sail or hardware. Compare `riscv/sail-riscv`
at `f352d8b70e2ad3d0796c3771c57a42f60138057a`, in `model/extensions/`:
`I/base_insts.sail` (`RTYPE`), `C/zca_insts.sail` (`C_JR`) and
`I/jalr_seq.sail` (`JALR`). The existing RV64 bridge is not an RV32 proof.

**Outside scope.** No whole-compiler theorem, privilege or protection model,
fetch faults, Zicfilp state, counters, execution timing or callers are certified.
