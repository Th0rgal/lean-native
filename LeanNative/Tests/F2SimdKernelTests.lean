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

/-! ## 5. Scalar instructions and product boundaries -/

private def a0 : Nat := (1 <<< 63) + 1
private def a2 : Nat := (1 <<< 63) + 2
private def pairA : Nat := a0 + (7 <<< 64) + (a2 <<< 128) + (11 <<< 192)
private def pairB : Nat := 3 + (9 <<< 64) + (a2 <<< 128) + (13 <<< 192)
private def p0 : Nat := (1 <<< 64) + (1 <<< 63) + 3
private def p2 : Nat := (1 <<< 126) + 4

#guard clmulEvalPrimHi a0 1 = some 0
#guard clmulEvalPrimLo a0 3 = some ((1 <<< 63) + 3)
#guard clmulEvalPrimHi a0 3 = some 1
#guard clmul128EvalRef pairA pairB = some p0
#guard clmul256EvalRef pairA pairB = some (p0 + (p2 <<< 128))
#guard clmul256EvenLanes pairA pairB = p0 + (p2 <<< 128)
#guard clmulEvalPrimHi (getLane 64 pairA 0) (getLane 64 pairA 1) = some 3
#guard checkF2BilinearBasis 128 128 clmul128LanePair clmul128LanePairRef
#guard checkF2BilinearBasis 256 256 clmul256EvenLanes clmul256EvenLanesRef
#guard !checkF2LinearBasis 128 (fun x => clmul128LanePair (swapRef x) 1) (clmul128LanePairRef · 1)

/-! ## 6. Distinct first and last bytes on either side of the lane boundary -/

private def edges : Nat := 0x11 + (0x22 <<< 120) + (0x33 <<< 128) + (0x44 <<< 248)
private def reversed : Nat := 0x22 + (0x11 <<< 120) + (0x44 <<< 128) + (0x33 <<< 248)

#guard byteRevEvalRef 1 edges = some (0x22 + (0x11 <<< 120))
#guard byteRevEvalRef 2 edges = some reversed
#guard byteBroadcastEvalRef 1 edges = some (0x11111111111111111111111111111111)
#guard byteBroadcastEvalRef 2 edges =
  some 0x3333333333333333333333333333333311111111111111111111111111111111
#guard shufbEvalPrimByte edges (15 <<< 120) 15 = some 0x22
#guard shufbEvalPrimByte edges (15 <<< 128) 16 = some 0x44
#guard shufbEvalPrimByte edges (0x8F <<< 128) 16 = some 0
#guard shufbEvalPrimByte edges (0x80 <<< 248) 31 = some 0
#guard !checkF2LinearBasis 256 (pshufb256 · byteRevCtrl128) (byteRevRef 2)
#guard checkShuffleCtrl 32 upperSwapCtrl
#guard !checkF2LinearBasis 256 (pshufb256 · upperSwapCtrl) (byteRevRef 2)

#print axioms clmulEvalPrimLo_spec
#print axioms clmulEvalPrimHi_spec
#print axioms clmulEvalPrimSpec_agrees
#print axioms clmul128_evalPrimOp
#print axioms clmul256_evalPrimOp
#print axioms clmul256_product
#print axioms clmul256_evalPrimOp_lane
#print axioms pshufb128Checked_evalPrimOp
#print axioms pshufb256Checked_evalPrimOp
#print axioms crcGf2Fold128_evalPrimOp
#print axioms clmul128_bilinear
#print axioms clmul256_bilinear
#print axioms clmul_basis_positive
#print axioms clmul_swapRef_rejected
#print axioms shufbEvalPrimSpec_agrees
#print axioms pshufb128_evalPrimOp
#print axioms pshufb256_evalPrimOp
#print axioms byteRev128_evalPrimOp
#print axioms byteRev256_evalPrimOp
#print axioms byteBroadcast128_evalPrimOp
#print axioms byteBroadcast256_evalPrimOp
#print axioms shuffle_permutation_rejected
#print axioms shuffle_upper_oob_rejected

/-! ## 7. Nibble transition, AES reduction and the 128-bit lane boundary -/

private def gfEdges : Nat := 0x0f + (0x80 <<< 120) + (0xff <<< 128) + (0x10 <<< 248)

#guard gf256EvalXtime 0x7f = some 0xfe
#guard gf256EvalXtime 0x80 = some 0x1b
#guard gf256EvalRef 5 16 gfEdges = none

private def expected128Mul3 : Nat := 0x11 + (0x9b <<< 120)
#guard gf256EvalRef 3 16 gfEdges = some expected128Mul3
#guard gf256SplitNibble128Mul3 gfEdges = expected128Mul3

private def expected128Mul9 : Nat := 0x77 + (0xec <<< 120)
#guard gf256EvalRef 9 16 gfEdges = some expected128Mul9
#guard gf256SplitNibble128Mul9 gfEdges = expected128Mul9

private def expected256Mul3 : Nat := 0x11 + (0x9b <<< 120) + (0x1a <<< 128) + (0x30 <<< 248)
#guard gf256EvalRef 3 32 gfEdges = some expected256Mul3
#guard gf256SplitNibble256Mul3 gfEdges = expected256Mul3

private def expected256Mul9 : Nat := 0x77 + (0xec <<< 120) + (0x46 <<< 128) + (0x90 <<< 248)
#guard gf256EvalRef 9 32 gfEdges = some expected256Mul9
#guard gf256SplitNibble256Mul9 gfEdges = expected256Mul9

#print axioms gf256EvalPrimByte_spec
#print axioms gf256EvalRef_agrees
#print axioms gf256SplitNibble128Mul3_evalPrimOp
#print axioms gf256SplitNibble128Mul9_evalPrimOp
#print axioms gf256SplitNibble256Mul3_evalPrimOp
#print axioms gf256SplitNibble256Mul9_evalPrimOp

end LeanNative.Tests.F2SimdKernel
