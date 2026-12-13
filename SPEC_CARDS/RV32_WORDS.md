# Register-only RV32 words

Run `lake build lean-native LeanNative.Proofs.RV32Words LeanNative.Proofs.AxiomCone`
and `python3 -B scripts/check_rv32_crypto_words.py` with Lean 4.36 and
Clang/LLD 18. The linked RV32IM fixture SHA-256 is
`c4cfc074c5b89669b00869cc7fbacf62c4d1fec840af9f73c016a41bba11a4b9`.

* Sources: `LeanNative/Tests/RV32CryptoWords.lean` defines SHA-256 choice,
  majority, big sigma 1 and a five-term sum, Keccak chi and parity on
  32-bit words, and an independent eight-input sum. Complement is XOR
  with the all-ones word. The fixture uses no external runtime helpers.
* Kernel: `Validated compressed pc bytes count source` requires a curried
  function of one through eight `UInt32` arguments and a `UInt32` result.
  `invoke` supplies `a0` through the last argument in order. The tactic
  checks the exact symbol extent, placement, instruction widths and inferred
  expression. Equality is for every initial register file, not test vectors.
  `Validated.firstExit` requires the link to be aligned and outside the
  image. Every fetch mapping loading these bytes reaches that link first
  with the source result in `a0`, unchanged data and non-temporary registers.
* Negative evidence: changing byte 26 of the eight-input sum replaces
  `a7` by `a6`. The kernel proves the altered result and refutes the original
  contract by first-exit agreement with only `a7` nonzero. Separate proofs
  reject a trailing return and arity nine. Replay checks source provenance,
  the executable dependency cone and the strict axiom list.
* Boundary: ELF parsing, image delivery and the local ISA model remain
  assumptions. No stack arguments, calls, full hash, 64-bit lane refinement,
  firmware or silicon claim. This validates outputs, not the compiler on
  arbitrary inputs. Unsupported normalizations can fail to produce a proof.
