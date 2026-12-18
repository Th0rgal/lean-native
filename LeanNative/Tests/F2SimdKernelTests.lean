import LeanNative.Certs.F2Simd
import LeanNative.Proofs.Passes.F2SimdProofs
import LeanNative.Proofs.SimdLoweringProofs

/-!
# F2 SIMD kernel tests (`LeanNative.Tests.F2SimdKernelTests`)

1. out-of-range shuffle control bytes (lower and upper 128-bit lane) are rejected;
2. the `clmul` lane-swap mutant and the cross-lane even-quadword leak are rejected;
3. `xor` lowered to `vbin or` fails lane-wise agreement;
4. the positive 128/256-bit kernels agree with the scalar reference; axioms of the new theorems.
-/

namespace LeanNative.Tests.F2SimdKernel

open LeanNative.Certs.F2Simd
open LeanNative.Proofs.Passes.F2Simd
open LeanNative.Proofs.SimdLowering
open LeanNative.Backend.SimdLower
open LeanNative.Semantics.Wave2Specs

/-! ## 1. Out-of-range shuffle control -/

#guard checkShuffleCtrl 16 16 = false
#guard pshufb128Checked 1 16 = none
#guard checkShuffleCtrl 32 (0x1F <<< 248) = false
#guard pshufb256Checked 1 (0x1F <<< 248) = none
#guard pshufb256Checked 1 (0x8F <<< 248) = some (pshufb256 1 (0x8F <<< 248))

/-! ## 2. `clmul` mutants -/

#guard clmul128Swap (1 <<< 64) (1 <<< 64) ≠ clmul128LanePairRef (1 <<< 64) (1 <<< 64)
#guard checkF2BilinearBasis 128 128 clmul128Swap clmul128LanePairRef = false
#guard clmul256EvenLanes (1 <<< 127) (1 <<< 65) = 0
#guard clmul256EvenLanesRef (1 <<< 127) (1 <<< 65) = 0
#guard clmul256EvenLanes (1 <<< 191) (1 <<< 191) = 1 <<< 254

/-! ## 3. `xor` emitted as `vbin or` -/

#guard wrongVBinXorMutant .bxor v2i64 [1#64, 0#64] [1#64, 0#64] = some [1#64, 0#64]
#guard wrongVBinXorMutant .add v2i64 [1#64, 0#64] [1#64, 0#64] =
  lanewiseCand .add v2i64 [1#64, 0#64] [1#64, 0#64]

/-! ## 4. Positive 128/256-bit kernels -/

#guard byteRev256 (1 <<< 136) = byteRevRef 2 (1 <<< 136)
#guard byteBroadcast256 0x7F = byteBroadcastRef 2 0x7F
#guard clmul256EvenLanes ((3 <<< 128) + 5) ((7 <<< 128) + 9) =
  clmul256EvenLanesRef ((3 <<< 128) + 5) ((7 <<< 128) + 9)
#guard crcGf2Fold128 ((1 <<< 64) + 2) = crcGf2Fold128Ref ((1 <<< 64) + 2)
#guard gf256SplitNibble256Mul9 0x13 = gf256ByteRef 9 32 0x13
#guard (LeanNative.IR.clmul64 0x8000000000000001 3).toNat = clmul64 0x8000000000000001 3 % 2 ^ 64

#print axioms clmul256EvenLanes_eq_ref
#print axioms clmul128Swap_refuted
#print axioms ir_clmul64_toNat
#print axioms ir_clmul64_eq_lanePairRef
#print axioms laneRef_bxor_byte
#print axioms byteRev128_bxor_lane
#print axioms wrongVBinXorMutant_not_contract
#print axioms lanewise_vbin_agrees_unit

end LeanNative.Tests.F2SimdKernel
