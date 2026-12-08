/-!
# F2-Linear & Lane-Basis Wide-SIMD Certificates (`LeanNative.Certs.F2Simd`)

Executable checkers whose soundness (`LeanNative.Proofs.Passes.F2SimdProofs`) reduces wide-SIMD
equivalence to small finite evaluations instead of 256/512-bit bit-blasting:
1. `checkUniformSimdLanes`: a lane-uniform kernel is checked on the `2 ^ w` single-lane inputs.
2. `checkF2LinearBasis`: F2-linear maps are checked on the `inBits` unit vectors `1 <<< k`.
3. Models: `clmulNat` carryless multiply, `pshufb128` / `pshufb256` (`vpshufb`), and split-nibble
   GF(2^8) constant multiply via two 16-byte lookup tables.
-/

namespace LeanNative.Certs.F2Simd

/-- All-ones mask of a `w`-bit lane. -/
def laneMask (w : Nat) : Nat := (1 <<< w) - 1

/-- Lane `i` of the packed vector `vec` with `w`-bit lanes. -/
def getLane (w vec i : Nat) : Nat := (vec >>> (i * w)) &&& laneMask w

/-- Pack `n` lanes `lane 0, …, lane (n-1)` (lane `0` lowest) by XOR of shifted lanes. -/
def packLanes (w : Nat) : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, lane => lane 0 ^^^ (packLanes w n (fun i => lane (i + 1)) <<< w)

/-- Apply the single-lane kernel `f` to each of the `n` lanes of `vec`. -/
def mapLanes (w n : Nat) (f : Nat → Nat) (vec : Nat) : Nat :=
  packLanes w n fun i => f (getLane w vec i)

/-- Apply the binary single-lane kernel `f` lane-wise to `a` and `b`. -/
def zipLanes (w n : Nat) (f : Nat → Nat → Nat) (a b : Nat) : Nat :=
  packLanes w n fun i => f (getLane w a i) (getLane w b i)

/-- Exhaustive check that `f` and `g` agree on every input `< bound`. -/
def checkBoundedUnary (bound : Nat) (f g : Nat → Nat) : Bool :=
  (List.range bound).all fun x => f x == g x

/-- Lane-uniform SIMD check: compare the single-lane kernels on all `2 ^ w` lane values. -/
def checkUniformSimdLanes (w : Nat) (f g : Nat → Nat) : Bool := checkBoundedUnary (2 ^ w) f g

/-- `f` is additive over F2 (`^^^`) on all naturals. -/
def IsF2Linear (f : Nat → Nat) : Prop := f 0 = 0 ∧ ∀ a b, f (a ^^^ b) = f a ^^^ f b

/-- Compare `f` and `g` on the unit vectors `1 <<< k`, `k < inBits`. -/
def checkF2LinearBasis (inBits : Nat) (f g : Nat → Nat) : Bool :=
  (List.range inBits).all fun k => f (1 <<< k) == g (1 <<< k)

/-- Bilinear basis check: `inA * inB` evaluations on pairs of unit vectors. -/
def checkF2BilinearBasis (inA inB : Nat) (f g : Nat → Nat → Nat) : Bool :=
  (List.range inA).all fun i => checkF2LinearBasis inB (f (1 <<< i)) (g (1 <<< i))

/-! ## Carryless multiplication -/

/-- Carryless product of `a` with the low `n` bits of `b` (GMP `Nat.xor` / `Nat.shiftLeft`). -/
def clmulNat : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | n + 1, a, b => clmulNat n a b ^^^ (if b.testBit n then a <<< n else 0)

/-- 64-bit `pclmulqdq` model. -/
def clmul64 (a b : Nat) : Nat := clmulNat 64 a b

/-- Horner reference: consume `b` from its low bit, shifting the partial product. -/
def clmulHorner : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | n + 1, a, b => (if b.testBit 0 then a else 0) ^^^ (clmulHorner n a (b >>> 1) <<< 1)

/-! ## `vpshufb` byte shuffles -/

/-- Output byte `i` of `vpshufb`: zero if control bit 7 is set, else a byte of the same 128-bit lane. -/
def shufbByte (data ctrl i : Nat) : Nat :=
  let c := getLane 8 ctrl i
  if c &&& 0x80 = 0 then getLane 8 data (i / 16 * 16 + (c &&& 0x0F)) else 0

/-- SSSE3 128-bit `pshufb`. -/
def pshufb128 (data ctrl : Nat) : Nat := packLanes 8 16 (shufbByte data ctrl)

/-- AVX2 256-bit `vpshufb` (two independent 128-bit half-lanes). -/
def pshufb256 (data ctrl : Nat) : Nat := packLanes 8 32 (shufbByte data ctrl)

/-! ## GF(2^8) -/

/-- Multiply by `x` modulo the AES polynomial `0x11b`. -/
def xtime (a : Nat) : Nat := if a &&& 0x80 = 0 then a <<< 1 else (a <<< 1) ^^^ 0x11b

/-- Russian-peasant GF(2^8) product over the low `n` bits of `b`. -/
def gfMulAux : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | n + 1, a, b => (if b.testBit 0 then a else 0) ^^^ gfMulAux n (xtime a) (b >>> 1)

/-- Polynomial GF(2^8) multiply `c • x` modulo `0x11b`. -/
def gfMul (c x : Nat) : Nat := gfMulAux 8 x c

/-- Split-nibble lookup of one byte: `loTbl[byte & 0xF] ^ hiTbl[byte >> 4]` (16-byte tables). -/
def splitNibbleByte (loTbl hiTbl byte : Nat) : Nat :=
  getLane 8 loTbl (byte &&& 0x0F) ^^^ getLane 8 hiTbl ((byte >>> 4) &&& 0x0F)

/-- Split-nibble GF(2^8) SIMD constant multiply over `numBytes` bytes (two `pshufb` lookups). -/
def gf256SplitNibbleSimd (numBytes loTbl hiTbl x : Nat) : Nat :=
  mapLanes 8 numBytes (splitNibbleByte loTbl hiTbl) x

/-- Split-nibble tables for `0x03 • x`: `gfLo3[i] = 3 • i`, `gfHi3[i] = 3 • (i << 4)`. -/
def gfLo3 : Nat := 0x111217141d1e1b18090a0f0c05060300
def gfHi3 : Nat := 0x0b3b6b5bcbfbab9b90a0f0c050603000

/-- Split-nibble tables for `0x09 • x` (AES `InvMixColumns`). -/
def gfLo9 : Nat := 0x777e656c535a41483f362d241b120900
def gfHi9 : Nat := 0x31a10a9a47d77cecdd4de676ab3b9000

/-! ## Concrete 256-bit schedule -/

/-- `vpshufb` control swapping the two 64-bit halves of each 128-bit lane. -/
def swapCtrl : Nat := packLanes 8 32 fun i => (i % 16 + 8) % 16

/-- Mask selecting the low 64-bit half of both 128-bit lanes. -/
def halfMask : Nat := (1 <<< 64) - 1 + (((1 <<< 64) - 1) <<< 128)

/-- Shift/mask reference for the half swap (a `vpshufd`-style schedule, no table lookup). -/
def swapRef (d : Nat) : Nat := ((d &&& halfMask) <<< 64) ^^^ ((d >>> 64) &&& halfMask)

end LeanNative.Certs.F2Simd
