# Wave Next 2: AMDGPU HSACO translation validation

Repository: lfglabs-dev/lean-native

Base: `b0d32bc8754f4982c6f6bda44d9a2096a4869e87`. Sources: `LeanNative/AMDGPU/`
and `LeanNative/Backend/LLVMAst/Eval.lean`.

## Contract

`LeanNative.AMDGPU.HsacoTV.hsaco_vec_add_matches_llvm` relates two frozen
ELF64 objects to the same parsed `define amdgpu_kernel` function. The module
roundtrip theorem recovers the source AST. `execWorkgroupFn` executes it with
four lanes in group zero. The host supplies 64-byte buffers at 4096, 4160 and
4224; the first two begin with `[1,2,3,4]` and `[10,20,30,40]` respectively.
`llvm_vec_add_i32` pins successful readback to `some [11,22,33,44]`.

`decodeHsaco` checks HSA ELF headers and selects a bounded `.text` function
using `.symtab`. `kernelLaunch` pairs it with the named 64-byte `.kd` in
`.rodata`. `parseKernelDesc` supplies the fixed LDS size, kernarg size and
kernel code properties. The supported layouts put the kernarg pointer in
`s[4:5]` on gfx1036 and `s[0:1]` on gfx942. `runAMDGCNWavefront` executes the instructions
for gfx1036 (RDNA2, flags 0x45) and gfx942 (CDNA3, flags 0x54c). Readback
for `vec_add_i32` requires four ended lanes and four defined words.

`hsaco_lds_barrier_gfx1036` and `hsaco_lds_barrier_gfx942` are machine-level
checks only: `lds_barrier_i32` reverses 100..115 to 115..100 across 16 lanes.
The host provides `hostDynamicLdsBytes = 64`; launch uses the maximum of this
and the descriptor's fixed size (zero in these objects).

## Falsification

* Wrong `e_machine` and crossed target flags must fail ELF decoding.
* Changing RDNA2 byte 307 to 0x4c produces subtraction instead of addition.
* Byte 305 set to 0x04 selects `s1` instead of `v1` and breaks LLVM agreement.
* RDNA2 byte 548 set to 16 shifts the LDS write by 16 bytes and breaks reversal.
* Changing CDNA3 byte 268 to 8 redirects the output store to B.
* Changing RDNA2 byte 558 to 0x80 removes the single decoded barrier. This is
  a structural check because lockstep scheduling can mask the missing fence.

## Scope and evidence

These are finite translations, not compiler correctness for arbitrary inputs.
The model covers straight-line kernels, x-axis IDs, global (1), shared LDS (3),
read-only constant (4) and private (5) accesses. It assumes data-race-free (DRF)
execution with convergent barriers, the fixture ABI and synchronous scheduling.
Relocation, hardware timing, divergent barriers and general HSA loading are outside
the claim. `fixtures/k.ll` records the `llc-18` commands; reproduction is external
to Lean. The LLVM proof parses the pretty-printed vector AST, not the IR file.

Build `LeanNativeAMDGPU LeanNativeProofs LeanNativeTests`. The roots are in
`LeanNative/Proofs/AxiomAudit.lean`; `WaveNext2AMDGPUSpecLock` fixes the
observations and address-space checks. `python3 scripts/check_amdgpu_isa_sync.py`
reconstructs the tables from the MIT XML under `verification/amdgpu-isa/`.
