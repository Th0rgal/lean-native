# RV32 leaf translation validation

**Question.** Given six executable bytes, does this leaf compute a specified
register operation in `a0`, preserve every other register, and return via `ra`?

**Kernel-checked.** `LeanNative.RV32Leaf.validate` takes a `Valid` certificate
for a concrete `Code`, an aligned PC and `Loaded` byte facts. It derives
`Returns` by fetching two instructions from an arbitrary immutable byte map,
decoding their fields and running the register/PC transitions. The supported
shape is an RV32I `ADD`, `SUB`, `SLTU`, `XOR`, `OR` or `AND` into x10 followed
by Zca `C.JR x1`. The returned PC has bit zero cleared. Unsupported instructions
or missing bytes yield no transition, not a successful no-op. No data memory
or stack access is present in this fragment.

**Use.** Construct `Code` from the linked function, prove `Valid` with
`decide +kernel`, then prove `Op.eval` equals the source function for all ABI
inputs. Apply `validate`. This checks the emitted result directly; it does not
trust LLVM to preserve the operation or require disassembly as a premise.

**Witness and counterexamples.** `LeanNative/Proofs/RV32Leaf.lean` checks
`33 b5 a5 00 82 80` with x10 = `0xffffffff` and x11 = 4. Reversing the
operands changes the result. A link-writing jump fails validation and a
missing final byte prevents completion.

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
