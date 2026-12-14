# RV32 Sail register effects

Run `bash scripts/check_rv32_sail_words.sh /path/to/Lean_RV32D` with
Lean 4.36 on `PATH`. Use the generated RV32D tree from the Verity Signer
`receipts/sail/README.md` replay at `9e29959`, based on sail-riscv
`f352d8b70e2ad3d0796c3771c57a42f60138057a`. The script checks selected
file hashes and Sail library revision, then extracts just `execute_RTYPE`,
`execute_ITYPE` and `execute_SHIFTIOP` without rewriting their bodies.

* `ports` checks the generated reads and writes for all 32 register indices
  against named Sail register effects. Zero reads as zero and ignores writes.
  `distinct` rules out aliasing between different indices.
* `Runs` interprets only pure results and unannotated reads and writes of
  mapped general registers. Its rules consume raw free-monad constructors,
  not decoded operators or desired results. Missing effects have no rule.
  `Runs.deterministic` proves uniqueness and `Runs.bind` composes derivations.
* For arbitrary register files and operand aliases, the generated actions for
  ADD, SUB, AND, OR, XOR, ADDI, ANDI, ORI, XORI, SLLI and SRLI have the
  specified local register effects. Shifts use legal counts 0 through 31.
  `xor_chain` uses the updated state for a dependent second instruction.
  `or_not_xor` refutes the wrong operator when both inputs are one.
* This is a new register-only interpretation, not a proof of equivalence to
  Sail's sequential interpreter. That interpreter depends on `Classical.choice`
  here and is not imported as a proof premise. The audited roots allow only
  `propext` and `Quot.sound`. Rebuilding and resolving the generated modules,
  compatibility edits, extraction and model configuration remain trusted.
  The input is an operation and register indices, not bytes. `alu_registers`
  supplies PC+4 on the local side; it does not prove Sail updates the PC.
  No fetch, decode, trap, memory, return, firmware or silicon claim follows.
