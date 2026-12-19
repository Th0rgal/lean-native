import Lean.Data.Json
import LeanNative.IR.Types
import LeanNative.IR.LNIR0
import LeanNative.Dataflow.Schedule
import LeanNative.Backend.TargetIR
import LeanNative.Backend.LLVMAst
import LeanNative.Backend.RuntimeAbi
import LeanNative.Backend.LLVMLower
import LeanNative.Backend.ExtAttrs
import LeanNative.Backend.VeIRValidator
import LeanNative.Backend.FastCheck
import LeanNative.Driver.BackendMode

/-!
# Zero-Trust Content-Addressed Artifact, Certificate & Stage-4 Receipt CAS (`LeanNative.Driver.ArtifactCache`)

Pure-Lean + `IO` content-addressed driver cache (zero `partial`, zero `unsafe`, zero external crypto FFI):
1. **Pure Total BLAKE3 & RFC 8032 Ed25519**:
   Computes canonical 64-hex lowercase BLAKE3 keys and verifies Stage-4 Ed25519 receipt signatures
   against `LEAN_NATIVE_TRUSTED_PUBKEY` / `TURBO_LEAN_PACK_TRUSTED_PUBKEY` fail-closed.
2. **Per-Declaration `LNIR0 → LLVMAst` Cache**:
   Keyed by BLAKE3 of `(compiler_version, arch, ltoMode, relevant_sigs, decl_lnir_repr)`.
   **Zero-TCB Rule**: every cache hit is re-parsed through `LLVMAst.parseModule`, checked by
   `VeIRValidator` on leaf scalar functions (rejecting `.ub`, `.poison`, or value divergence across
   SplitMix64 + boundary + overshift samples), and cross-checked against `LLVMLower.lowerDeclToFn`;
   any tampered or corrupt cache entry falls back fail-closed to fresh `lowerDeclToFn`.
3. **Zero-Trust G10 `Schedule` Certificate CAS (`/v1/cas/certs/{key}`)**:
   Every cached `lnir_schedule_cert` witness is re-validated through `Dataflow.checkScheduleLegal`
   (`Dataflow.checked`), falling back fail-closed to `.seq` on any invalid or tampered witness.
4. **Stage-4 Compilation & Verification Receipt CAS (`/v1/cas/receipts/{key}` & `--receipt-out`)**:
   Canonical receipt key, atomic local persistence under `LEAN_NATIVE_CACHE_DIR/receipts/<key>.json`,
   optional Ed25519 signing/verification, and best-effort `curl` HTTP sync.
-/

namespace LeanNative.Driver.ArtifactCache

open Lean (Json)
open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Dataflow
open LeanNative.Backend.TargetIR
open LeanNative.Backend.LLVMAst
open LeanNative.Backend.RuntimeAbi
open LeanNative.Backend.LLVMLower
open LeanNative.Backend.VeIRValidator
open LeanNative.Backend.FastCheck
open LeanNative.Driver

def compilerCacheVersion : String := s!"2.0.0+lean.{Lean.versionString}.{Lean.githash}"

/-! ## 1. Pure Total BLAKE3 (RFC / Official Reference Port) -/

namespace Blake3

def iv : Array UInt32 :=
  #[0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A,
    0x510E527F, 0x9B05688C, 0x1F83D9AB, 0x5BE0CD19]

def msgPerm : Array Nat :=
  #[2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8]

def flagChunkStart : UInt32 := 1
def flagChunkEnd   : UInt32 := 2
def flagParent     : UInt32 := 4
def flagRoot       : UInt32 := 8

private def rotr32 (x n : UInt32) : UInt32 :=
  (x >>> n) ||| (x <<< (32 - n))

private def mixG (s : Array UInt32) (a b c d : Nat) (mx my : UInt32) : Array UInt32 :=
  let sa1 := s.getD a 0 + s.getD b 0 + mx
  let sd1 := rotr32 (s.getD d 0 ^^^ sa1) 16
  let sc1 := s.getD c 0 + sd1
  let sb1 := rotr32 (s.getD b 0 ^^^ sc1) 12
  let sa2 := sa1 + sb1 + my
  let sd2 := rotr32 (sd1 ^^^ sa2) 8
  let sc2 := sc1 + sd2
  let sb2 := rotr32 (sb1 ^^^ sc2) 7
  (((s.set! a sa2).set! b sb2).set! c sc2).set! d sd2

private def permuteWords (m : Array UInt32) : Array UInt32 :=
  msgPerm.map fun idx => m.getD idx 0

private def roundFn (s m : Array UInt32) : Array UInt32 :=
  let s := mixG s 0 4 8  12 (m.getD 0 0)  (m.getD 1 0)
  let s := mixG s 1 5 9  13 (m.getD 2 0)  (m.getD 3 0)
  let s := mixG s 2 6 10 14 (m.getD 4 0)  (m.getD 5 0)
  let s := mixG s 3 7 11 15 (m.getD 6 0)  (m.getD 7 0)
  let s := mixG s 0 5 10 15 (m.getD 8 0)  (m.getD 9 0)
  let s := mixG s 1 6 11 12 (m.getD 10 0) (m.getD 11 0)
  let s := mixG s 2 7 8  13 (m.getD 12 0) (m.getD 13 0)
  mixG s 3 4 9 14 (m.getD 14 0) (m.getD 15 0)

def compressCV (cv m : Array UInt32) (counter : UInt64) (blockLen flags : UInt32) : Array UInt32 := Id.run do
  let mut s : Array UInt32 := #[
    cv.getD 0 0, cv.getD 1 0, cv.getD 2 0, cv.getD 3 0,
    cv.getD 4 0, cv.getD 5 0, cv.getD 6 0, cv.getD 7 0,
    iv.getD 0 0, iv.getD 1 0, iv.getD 2 0, iv.getD 3 0,
    counter.toUInt32, (counter >>> 32).toUInt32, blockLen, flags
  ]
  let mut w := m
  for r in [0:7] do
    s := roundFn s w
    if r < 6 then
      w := permuteWords w
  let mut out : Array UInt32 := Array.mkEmpty 8
  for i in [0:8] do
    out := out.push (s.getD i 0 ^^^ s.getD (i + 8) 0)
  return out

private def blockWordsAt (data : ByteArray) (offset len : Nat) : Array UInt32 := Id.run do
  let mut out : Array UInt32 := Array.mkEmpty 16
  for i in [0:16] do
    let base := offset + 4 * i
    let b0 : UInt32 := if 4 * i < len then (data.get! base).toUInt32 else 0
    let b1 : UInt32 := if 4 * i + 1 < len then (data.get! (base + 1)).toUInt32 else 0
    let b2 : UInt32 := if 4 * i + 2 < len then (data.get! (base + 2)).toUInt32 else 0
    let b3 : UInt32 := if 4 * i + 3 < len then (data.get! (base + 3)).toUInt32 else 0
    out := out.push (b0 ||| (b1 <<< 8) ||| (b2 <<< 16) ||| (b3 <<< 24))
  return out

private def mergeEvenStack : Nat → Nat → List (Array UInt32) → Array UInt32 →
    List (Array UInt32) × Array UInt32
  | 0, _, stack, cv => (stack, cv)
  | fuel + 1, total, left :: rest, cv =>
    if total % 2 == 0 then
      let merged := compressCV iv (left ++ cv) 0 64 flagParent
      mergeEvenStack fuel (total / 2) rest merged
    else (left :: rest, cv)
  | _ + 1, _, [], cv => ([], cv)

private def finalizeStack : List (Array UInt32) → Array UInt32 → Array UInt32
  | [], cv => cv
  | [left], cv => compressCV iv (left ++ cv) 0 64 (flagParent ||| flagRoot)
  | left :: rest, cv =>
    finalizeStack rest (compressCV iv (left ++ cv) 0 64 flagParent)

private def cvToBytes (cv : Array UInt32) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity 32
  for i in [0:8] do
    let w := cv.getD i 0
    out := out.push w.toUInt8
    out := out.push (w >>> 8).toUInt8
    out := out.push (w >>> 16).toUInt8
    out := out.push (w >>> 24).toUInt8
  return out

/-- Total 32-byte BLAKE3 digest of `data` across arbitrary single-chunk and multi-chunk inputs. -/
def hash (data : ByteArray) : ByteArray := Id.run do
  let totalLen := data.size
  let fullPrefixChunks := if totalLen ≤ 1024 then 0 else (totalLen - 1) / 1024
  let mut stack : List (Array UInt32) := []
  for ci in [0:fullPrefixChunks] do
    let chunkOff := ci * 1024
    let mut cv := iv
    for bi in [0:16] do
      let fl :=
        (if bi == 0 then flagChunkStart else 0) |||
        (if bi == 15 then flagChunkEnd else 0)
      cv := compressCV cv (blockWordsAt data (chunkOff + 64 * bi) 64) ci.toUInt64 64 fl
    let (stackNext, cvMerged) := mergeEvenStack 64 (ci + 1) stack cv
    stack := cvMerged :: stackNext
  let remOff := fullPrefixChunks * 1024
  let remLen := totalLen - remOff
  let nb := max 1 ((remLen + 63) / 64)
  let mut cv := iv
  for bi in [0:nb - 1] do
    let blkOff := remOff + 64 * bi
    let blkLen := min 64 (totalLen - blkOff)
    let fl := if bi == 0 then flagChunkStart else 0
    cv := compressCV cv (blockWordsAt data blkOff blkLen) fullPrefixChunks.toUInt64 blkLen.toUInt32 fl
  let lastOff := remOff + 64 * (nb - 1)
  let lastLen := totalLen - lastOff
  let lastFl := (if nb == 1 then flagChunkStart else 0) ||| flagChunkEnd
  match stack with
  | [] =>
    let outCv := compressCV cv (blockWordsAt data lastOff lastLen) fullPrefixChunks.toUInt64
      lastLen.toUInt32 (lastFl ||| flagRoot)
    return cvToBytes outCv
  | _ =>
    let lastCv := compressCV cv (blockWordsAt data lastOff lastLen) fullPrefixChunks.toUInt64
      lastLen.toUInt32 lastFl
    return cvToBytes (finalizeStack stack lastCv)

end Blake3

private def lowerHexNibble (n : UInt8) : Char :=
  let v := (n &&& 0x0F).toNat
  if v < 10 then Char.ofNat ('0'.toNat + v) else Char.ofNat ('a'.toNat + (v - 10))

def bytesToLowerHex (bs : ByteArray) : String := Id.run do
  let mut cs : Array Char := Array.mkEmpty (bs.size * 2)
  for i in [0:bs.size] do
    let b := bs.get! i
    cs := cs.push (lowerHexNibble (b >>> 4))
    cs := cs.push (lowerHexNibble b)
  return String.ofList cs.toList

private def hexCharVal? (c : Char) : Option UInt8 :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat).toUInt8
  else if 'a' ≤ c && c ≤ 'f' then some (10 + c.toNat - 'a'.toNat).toUInt8
  else if 'A' ≤ c && c ≤ 'F' then some (10 + c.toNat - 'A'.toNat).toUInt8
  else none

def hexToBytes? (hex : String) : Option ByteArray := do
  let cs := hex.toList.toArray
  if cs.size % 2 != 0 then none
  else
    let mut out := ByteArray.emptyWithCapacity (cs.size / 2)
    for i in [0:cs.size / 2] do
      let hi ← hexCharVal? cs[2 * i]!
      let lo ← hexCharVal? cs[2 * i + 1]!
      out := out.push ((hi <<< 4) ||| lo)
    some out

def blake3Hex (data : ByteArray) : String :=
  bytesToLowerHex (Blake3.hash data)

def blake3Str (s : String) : String :=
  blake3Hex s.toUTF8

/-- Strict 64-character lowercase hex check preventing path traversal and URL injection. -/
def isValidCasKey (k : String) : Bool :=
  k.length == 64 && k.toList.all fun c => ('0' ≤ c && c ≤ '9') || ('a' ≤ c && c ≤ 'f')

/-! ## 2. Pure Total SHA-512 & RFC 8032 Ed25519 Signature Verification / Signing -/

namespace Ed25519

private def sha512K : Array UInt64 := #[
  0x428a2f98d728ae22, 0x7137449123ef65cd, 0xb5c0fbcfec4d3b2f, 0xe9b5dba58189dbbc,
  0x3956c25bf348b538, 0x59f111f1b605d019, 0x923f82a4af194f9b, 0xab1c5ed5da6d8118,
  0xd807aa98a3030242, 0x12835b0145706fbe, 0x243185be4ee4b28c, 0x550c7dc3d5ffb4e2,
  0x72be5d74f27b896f, 0x80deb1fe3b1696b1, 0x9bdc06a725c71235, 0xc19bf174cf692694,
  0xe49b69c19ef14ad2, 0xefbe4786384f25e3, 0x0fc19dc68b8cd5b5, 0x240ca1cc77ac9c65,
  0x2de92c6f592b0275, 0x4a7484aa6ea6e483, 0x5cb0a9dcbd41fbd4, 0x76f988da831153b5,
  0x983e5152ee66dfab, 0xa831c66d2db43210, 0xb00327c898fb213f, 0xbf597fc7beef0ee4,
  0xc6e00bf33da88fc2, 0xd5a79147930aa725, 0x06ca6351e003826f, 0x142929670a0e6e70,
  0x27b70a8546d22ffc, 0x2e1b21385c26c926, 0x4d2c6dfc5ac42aed, 0x53380d139d95b3df,
  0x650a73548baf63de, 0x766a0abb3c77b2a8, 0x81c2c92e47edaee6, 0x92722c851482353b,
  0xa2bfe8a14cf10364, 0xa81a664bbc423001, 0xc24b8b70d0f89791, 0xc76c51a30654be30,
  0xd192e819d6ef5218, 0xd69906245565a910, 0xf40e35855771202a, 0x106aa07032bbd1b8,
  0x19a4c116b8d2d0c8, 0x1e376c085141ab53, 0x2748774cdf8eeb99, 0x34b0bcb5e19b48a8,
  0x391c0cb3c5c95a63, 0x4ed8aa4ae3418acb, 0x5b9cca4f7763e373, 0x682e6ff3d6b2b8a3,
  0x748f82ee5defb2fc, 0x78a5636f43172f60, 0x84c87814a1f0ab72, 0x8cc702081a6439ec,
  0x90befffa23631e28, 0xa4506cebde82bde9, 0xbef9a3f7b2c67915, 0xc67178f2e372532b,
  0xca273eceea26619c, 0xd186b8c721c0c207, 0xeada7dd6cde0eb1e, 0xf57d4f7fee6ed178,
  0x06f067aa72176fba, 0x0a637dc5a2c898a6, 0x113f9804bef90dae, 0x1b710b35131c471b,
  0x28db77f523047d84, 0x32caab7b40c72493, 0x3c9ebe0a15c9bebc, 0x431d67c49c100d4c,
  0x4cc5d4becb3e42b6, 0x597f299cfc657e2a, 0x5fcb6fab3ad6faec, 0x6c44198c4a475817
]

private def rotr64 (x n : UInt64) : UInt64 :=
  (x >>> n) ||| (x <<< (64 - n))

def sha512 (msg : ByteArray) : ByteArray := Id.run do
  let bitLen := msg.size * 8
  let rem := (msg.size + 1) % 128
  let padZeros := if rem ≤ 112 then 112 - rem else 240 - rem
  let mut padded := msg.push 0x80
  for _ in [0:padZeros + 8] do
    padded := padded.push 0
  let lenU64 := bitLen.toUInt64
  for i in [0:8] do
    let sh := (7 - i).toUInt64 * 8
    padded := padded.push (lenU64 >>> sh).toUInt8
  let mut h0 : UInt64 := 0x6a09e667f3bcc908
  let mut h1 : UInt64 := 0xbb67ae8584caa73b
  let mut h2 : UInt64 := 0x3c6ef372fe94f82b
  let mut h3 : UInt64 := 0xa54ff53a5f1d36f1
  let mut h4 : UInt64 := 0x510e527fade682d1
  let mut h5 : UInt64 := 0x9b05688c2b3e6c1f
  let mut h6 : UInt64 := 0x1f83d9abfb41bd6b
  let mut h7 : UInt64 := 0x5be0cd19137e2179
  let numBlocks := padded.size / 128
  for bi in [0:numBlocks] do
    let mut w : Array UInt64 := Array.mkEmpty 80
    let base := bi * 128
    for i in [0:16] do
      let o := base + 8 * i
      let mut word : UInt64 := 0
      for j in [0:8] do
        word := (word <<< 8) ||| (padded.get! (o + j)).toUInt64
      w := w.push word
    for i in [16:80] do
      let w15 := w.getD (i - 15) 0
      let w2  := w.getD (i - 2) 0
      let s0 := rotr64 w15 1 ^^^ rotr64 w15 8 ^^^ (w15 >>> 7)
      let s1 := rotr64 w2 19 ^^^ rotr64 w2 61 ^^^ (w2 >>> 6)
      w := w.push (w.getD (i - 16) 0 + s0 + w.getD (i - 7) 0 + s1)
    let mut a := h0; let mut b := h1; let mut c := h2; let mut d := h3
    let mut e := h4; let mut f := h5; let mut g := h6; let mut h := h7
    for i in [0:80] do
      let S1 := rotr64 e 14 ^^^ rotr64 e 18 ^^^ rotr64 e 41
      let ch := (e &&& f) ^^^ ((~~~e) &&& g)
      let temp1 := h + S1 + ch + sha512K.getD i 0 + w.getD i 0
      let S0 := rotr64 a 28 ^^^ rotr64 a 34 ^^^ rotr64 a 39
      let maj := (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)
      let temp2 := S0 + maj
      h := g; g := f; f := e; e := d + temp1
      d := c; c := b; b := a; a := temp1 + temp2
    h0 := h0 + a; h1 := h1 + b; h2 := h2 + c; h3 := h3 + d
    h4 := h4 + e; h5 := h5 + f; h6 := h6 + g; h7 := h7 + h
  let mut out := ByteArray.emptyWithCapacity 64
  for word in [h0, h1, h2, h3, h4, h5, h6, h7] do
    for j in [0:8] do
      let sh := (7 - j).toUInt64 * 8
      out := out.push (word >>> sh).toUInt8
  return out

private def fieldP : Nat := 2 ^ 255 - 19
private def groupL : Nat := 2 ^ 252 + 27742317777372353535851937790883648493

private def powMod (base exp m : Nat) : Nat := Id.run do
  let mut acc : Nat := 1 % m
  let mut b : Nat := base % m
  let mut e : Nat := exp
  for _ in [0:260] do
    if e == 0 then break
    if e % 2 == 1 then acc := (acc * b) % m
    b := (b * b) % m
    e := e / 2
  return acc

private def fAdd (a b : Nat) : Nat := (a + b) % fieldP
private def fSub (a b : Nat) : Nat := (a + fieldP - (b % fieldP)) % fieldP
private def fMul (a b : Nat) : Nat := (a * b) % fieldP
private def fInv (a : Nat) : Nat := powMod a (fieldP - 2) fieldP

private def curveD : Nat := fSub 0 (fMul 121665 (fInv 121666))
private def sqrtM1 : Nat := powMod 2 ((fieldP - 1) / 4) fieldP

structure ExtPoint where
  x : Nat
  y : Nat
  z : Nat
  t : Nat
  deriving Repr, DecidableEq

private def neutralPoint : ExtPoint := { x := 0, y := 1, z := 1, t := 0 }

private def basePoint : ExtPoint :=
  let y := fMul 4 (fInv 5)
  let x := 15112221349535400772501151409588531511454012693041857206046113283949847762202
  { x := x, y := y, z := 1, t := fMul x y }

private def pointAdd (p1 p2 : ExtPoint) : ExtPoint :=
  let a := fMul (fSub p1.y p1.x) (fSub p2.y p2.x)
  let b := fMul (fAdd p1.y p1.x) (fAdd p2.y p2.x)
  let c := fMul (fMul 2 curveD) (fMul p1.t p2.t)
  let d := fMul 2 (fMul p1.z p2.z)
  let e := fSub b a
  let f := fSub d c
  let g := fAdd d c
  let h := fAdd b a
  { x := fMul e f, y := fMul g h, z := fMul f g, t := fMul e h }

private def scalarMul (s : Nat) (pt : ExtPoint) : ExtPoint := Id.run do
  let mut res := neutralPoint
  let mut cur := pt
  let mut k := s
  for _ in [0:256] do
    if k == 0 then break
    if k % 2 == 1 then res := pointAdd res cur
    cur := pointAdd cur cur
    k := k / 2
  return res

private def bytesToNatLE (bs : ByteArray) : Nat := Id.run do
  let mut acc : Nat := 0
  for i in [0:bs.size] do
    let idx := bs.size - 1 - i
    acc := acc * 256 + (bs.get! idx).toNat
  return acc

private def natToBytesLE32 (n : Nat) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity 32
  let mut cur := n
  for _ in [0:32] do
    out := out.push (cur % 256).toUInt8
    cur := cur / 256
  return out

private def encodePoint (pt : ExtPoint) : ByteArray :=
  let zi := fInv pt.z
  let x := fMul pt.x zi
  let y := fMul pt.y zi
  let bs := natToBytesLE32 y
  let last := bs.get! 31 ||| (if x % 2 == 1 then 0x80 else 0)
  bs.set! 31 last

private def decodePoint? (bs : ByteArray) : Option ExtPoint := do
  if bs.size != 32 then none
  else
    let sign := ((bs.get! 31) >>> 7).toNat
    let cleared := bs.set! 31 (bs.get! 31 &&& 0x7F)
    let y := bytesToNatLE cleared
    if y ≥ fieldP then none
    else
      let y2 := fMul y y
      let u := fSub y2 1
      let v := fAdd (fMul curveD y2) 1
      let v3 := fMul v (fMul v v)
      let v7 := fMul v3 (fMul v3 v)
      let x0 := fMul (fMul u v3) (powMod (fMul u v7) ((fieldP - 5) / 8) fieldP)
      let check := fMul v (fMul x0 x0)
      let x1 ←
        if check == u then some x0
        else if check == fSub 0 u then some (fMul x0 sqrtM1)
        else none
      if x1 == 0 && sign == 1 then none
      else
        let x := if x1 % 2 == sign then x1 else fieldP - x1
        some { x := x, y := y, z := 1, t := fMul x y }

private def clampSecretScalar (digest64 : ByteArray) : Nat × ByteArray := Id.run do
  let mut lo := ByteArray.emptyWithCapacity 32
  for i in [0:32] do
    lo := lo.push (digest64.get! i)
  lo := lo.set! 0 (lo.get! 0 &&& 248)
  lo := lo.set! 31 ((lo.get! 31 &&& 63) ||| 64)
  let mut prefix32 := ByteArray.emptyWithCapacity 32
  for i in [32:64] do
    prefix32 := prefix32.push (digest64.get! i)
  return (bytesToNatLE lo, prefix32)

/-- Derive the 32-byte RFC 8032 Ed25519 public key from a 32-byte signing seed. -/
def publicKeyFromSeed? (seed32 : ByteArray) : Option ByteArray :=
  if seed32.size != 32 then none
  else
    let (a, _) := clampSecretScalar (sha512 seed32)
    some (encodePoint (scalarMul a basePoint))

/-- Sign `msg` with a 32-byte RFC 8032 Ed25519 seed, returning `(pubkey32, sig64)`. -/
def signWithSeed? (seed32 msg : ByteArray) : Option (ByteArray × ByteArray) := do
  if seed32.size != 32 then none
  else
    let (a, prefix32) := clampSecretScalar (sha512 seed32)
    let pubKey := encodePoint (scalarMul a basePoint)
    let r := bytesToNatLE (sha512 (prefix32 ++ msg)) % groupL
    let rEnc := encodePoint (scalarMul r basePoint)
    let k := bytesToNatLE (sha512 (rEnc ++ pubKey ++ msg)) % groupL
    let s := (r + k * a) % groupL
    some (pubKey, rEnc ++ natToBytesLE32 s)

/-- Verify a 64-byte RFC 8032 Ed25519 signature (`[S]B = R + [k]A`, strict `S < L`). -/
def verify (pubKey32 msg sig64 : ByteArray) : Bool :=
  if pubKey32.size != 32 || sig64.size != 64 then false
  else
    let rBytes := sig64.extract 0 32
    let sBytes := sig64.extract 32 64
    let s := bytesToNatLE sBytes
    if s ≥ groupL then false
    else
      match decodePoint? pubKey32, decodePoint? rBytes with
      | some aPt, some rPt =>
        let k := bytesToNatLE (sha512 (rBytes ++ pubKey32 ++ msg)) % groupL
        let lhs := scalarMul s basePoint
        let rhs := pointAdd rPt (scalarMul k aPt)
        encodePoint lhs == encodePoint rhs
      | _, _ => false

end Ed25519

/-! ## 3. Cache Root Resolution, Atomic Disk Writes & Read-Only CAS Discovery -/

/-- Resolve `LEAN_NATIVE_CACHE_DIR`, defaulting to `$XDG_CACHE_HOME/lean-native/cas` or `.lake/lean-native-cas`. -/
def resolveCacheDir : IO System.FilePath := do
  if let some dir ← IO.getEnv "LEAN_NATIVE_CACHE_DIR" then
    let t := dir.trimAscii.toString
    if !t.isEmpty then return System.FilePath.mk t
  if let some xdg ← IO.getEnv "XDG_CACHE_HOME" then
    let t := xdg.trimAscii.toString
    if !t.isEmpty then return System.FilePath.mk t / "lean-native" / "cas"
  return System.FilePath.mk ".lake/lean-native-cas"

def cacheDisabled : IO Bool := do
  let v := ((← IO.getEnv "LEAN_NATIVE_CACHE_DISABLE").getD "").trimAscii.toString.toLower
  return v == "1" || v == "true"

/-- Parse colon-separated read-only host CAS roots from `TURBO_LEAN_RO_CAS_DIR` (`WIRE_CONTRACT.md` §1.2). -/
def roCasRoots : IO (List System.FilePath) := do
  let raw := ((← IO.getEnv "TURBO_LEAN_RO_CAS_DIR").getD "").trimAscii.toString
  if raw.isEmpty then return []
  return (raw.splitOn ":").filterMap fun part =>
    let t := part.trimAscii.toString
    if t.isEmpty then none else some (System.FilePath.mk t)

/-- Look up a content-addressed blob in `TURBO_LEAN_RO_CAS_DIR` checking `<dir>/<k[0..2]>/<k>` then `<dir>/<k>`. -/
def readRoCasBlob? (key : String) : IO (Option ByteArray) := do
  if !isValidCasKey key then return none
  let shard := (key.take 2).toString
  for root in (← roCasRoots) do
    for cand in [root / shard / key, root / key] do
      try
        let md ← cand.symlinkMetadata
        if md.type == .file && md.byteSize > 0 then
          let bs ← IO.FS.readBinFile cand
          if blake3Hex bs == key then
            return some bs
      catch _ => pure ()
  return none

/-- Atomically write `content` via a unique sibling `.tmp` file + `IO.FS.rename`. -/
def writeFileAtomic (path : System.FilePath) (content : String) : IO Unit := do
  if let some parent := path.parent then
    IO.FS.createDirAll parent
  let nonce ← IO.monoNanosNow
  let rnd ← IO.rand 0 1000000000
  let tmp := System.FilePath.mk s!"{path}.tmp.{nonce}.{rnd}"
  IO.FS.writeFile tmp content
  try
    IO.FS.rename tmp path
  catch e =>
    try IO.FS.removeFile tmp catch _ => pure ()
    throw e

/-! ## 4. Optional Remote HTTP `curl` Sync (`LEANCI_CAS_URL` / `TURBO_LEAN_REMOTE_CACHE`) -/

def sanitizeRemoteBaseUrl? (raw : String) : Option String :=
  let t := (raw.trimAscii.toString.dropSuffix "/").toString
  if t.isEmpty || t.toLower == "off" || t.length > 512 then none
  else if !(t.startsWith "http://" || t.startsWith "https://") then none
  else if t.toList.any (fun c => c.isWhitespace || c == '\n' || c == '\r' || c == '"') then none
  else some t

def resolveRemoteCasUrl? : IO (Option String) := do
  for v in ["LEANCI_CAS_URL", "TURBO_LEAN_REMOTE_CACHE", "LEANCI_CACHE_PROXY_URL"] do
    if let some raw ← IO.getEnv v then
      if let some clean := sanitizeRemoteBaseUrl? raw then
        return some clean
  return none

private def resolveRemoteCasToken : IO String := do
  for v in ["LEANCI_CACHE_PROXY_TOKEN", "TURBO_LEAN_REMOTE_TOKEN", "LEANCI_API_TOKEN"] do
    if let some tok ← IO.getEnv v then
      let t := tok.trimAscii.toString
      if !t.isEmpty && t.utf8ByteSize ≤ 2048 && !t.contains '\n' && !t.contains '\r' then
        return t
  return ""

private def hasZstdMagic (bs : ByteArray) : Bool :=
  bs.size ≥ 4 && bs.get! 0 == 0x28 && bs.get! 1 == 0xB5 && bs.get! 2 == 0x2F && bs.get! 3 == 0xFD

private def decompressZstdOrUtf8? (bs : ByteArray) : IO (Option String) := do
  if !hasZstdMagic bs then
    return String.fromUTF8? bs
  let tmpBase := (← IO.getEnv "TMPDIR").getD "/tmp"
  let tmpIn := System.FilePath.mk s!"{tmpBase}/ln-cas-zst-{← IO.monoNanosNow}-{← IO.rand 0 999999}"
  try
    IO.FS.writeBinFile tmpIn bs
    let out ← IO.Process.output { cmd := "zstd", args := #["-d", "-q", "-c", tmpIn.toString] }
    if out.exitCode == 0 then return some out.stdout else return none
  catch _ =>
    return none
  finally
    try IO.FS.removeFile tmpIn catch _ => pure ()

private def compressZstdBytes (text : String) : IO (ByteArray × String) := do
  let tmpBase := (← IO.getEnv "TMPDIR").getD "/tmp"
  let stem := s!"{tmpBase}/ln-cas-put-{← IO.monoNanosNow}-{← IO.rand 0 999999}"
  let tmpIn := System.FilePath.mk s!"{stem}.json"
  let tmpOut := System.FilePath.mk s!"{stem}.zst"
  try
    IO.FS.writeFile tmpIn text
    let out ← IO.Process.output { cmd := "zstd", args := #["-q", "-f", tmpIn.toString, "-o", tmpOut.toString] }
    if out.exitCode == 0 && (← tmpOut.pathExists) then
      return (← IO.FS.readBinFile tmpOut, "application/zstd")
    return (text.toUTF8, "application/json")
  catch _ =>
    return (text.toUTF8, "application/json")
  finally
    try IO.FS.removeFile tmpIn catch _ => pure ()
    try IO.FS.removeFile tmpOut catch _ => pure ()

/-- Best-effort HTTP `GET <baseUrl>/v1/cas/<bucket>/<key>` passing Bearer auth via `stdin` (`--header @-`). -/
def remoteCasGetText? (bucket key : String) : IO (Option String) := do
  if !isValidCasKey key || (bucket != "certs" && bucket != "receipts") then return none
  let some baseUrl ← resolveRemoteCasUrl? | return none
  let tok ← resolveRemoteCasToken
  let tmpBase := (← IO.getEnv "TMPDIR").getD "/tmp"
  let outFile := System.FilePath.mk s!"{tmpBase}/ln-cas-get-{← IO.monoNanosNow}-{← IO.rand 0 999999}"
  try
    let url := s!"{baseUrl}/v1/cas/{bucket}/{key}"
    let mut args := #["-q", "--silent", "--fail", "--max-time", "3", "--proto", "=https,http",
      "--globoff", "-o", outFile.toString, "--url", url]
    if !tok.isEmpty then args := args ++ #["--header", "@-"]
    let child ← IO.Process.spawn {
      cmd := "curl", args := args,
      stdin := .piped, stdout := .null, stderr := .null }
    if !tok.isEmpty then
      child.stdin.putStrLn s!"Authorization: Bearer {tok}"
      child.stdin.flush
    let (_, child') ← child.takeStdin
    let code ← child'.wait
    if code != 0 || !(← outFile.pathExists) then return none
    let raw ← IO.FS.readBinFile outFile
    decompressZstdOrUtf8? raw
  catch _ =>
    return none
  finally
    try IO.FS.removeFile outFile catch _ => pure ()

/-- Best-effort HTTP `PUT <baseUrl>/v1/cas/<bucket>/<key>` passing Bearer auth via `stdin` (`--header @-`). -/
def remoteCasPutText (bucket key text : String) (useZstd : Bool := false) : IO Unit := do
  if !isValidCasKey key || (bucket != "certs" && bucket != "receipts") then return
  let ro := ((← IO.getEnv "LEAN_NATIVE_REMOTE_READONLY").getD "").trimAscii.toString
  if ro == "1" || ro.toLower == "true" then return
  let some baseUrl ← resolveRemoteCasUrl? | return
  let tok ← resolveRemoteCasToken
  let tmpBase := (← IO.getEnv "TMPDIR").getD "/tmp"
  let payloadFile := System.FilePath.mk s!"{tmpBase}/ln-cas-up-{← IO.monoNanosNow}-{← IO.rand 0 999999}"
  try
    let (bodyBytes, contentType) ←
      if useZstd then compressZstdBytes text else pure (text.toUTF8, "application/json")
    IO.FS.writeBinFile payloadFile bodyBytes
    let url := s!"{baseUrl}/v1/cas/{bucket}/{key}"
    let mut args := #["-q", "--silent", "--fail", "--max-time", "3", "--proto", "=https,http",
      "--globoff", "-X", "PUT", "--header", s!"Content-Type: {contentType}",
      "--data-binary", s!"@{payloadFile}", "--url", url]
    if !tok.isEmpty then args := args ++ #["--header", "@-"]
    let child ← IO.Process.spawn {
      cmd := "curl", args := args,
      stdin := .piped, stdout := .null, stderr := .null }
    if !tok.isEmpty then
      child.stdin.putStrLn s!"Authorization: Bearer {tok}"
      child.stdin.flush
    let (_, child') ← child.takeStdin
    let _ ← child'.wait
  catch _ =>
    pure ()
  finally
    try IO.FS.removeFile payloadFile catch _ => pure ()

/-! ## 5. Per-Declaration `LNIR0 → LLVMAst` Cache with Zero-TCB `LLVMAst.Parse` + `VeIRValidator` Gate -/

structure DeclCacheStats where
  declHits          : Nat := 0
  declMisses        : Nat := 0
  tamperedFallbacks : Nat := 0
  deriving Repr, DecidableEq, Inhabited, BEq

/-- Quick scalar evaluator for single-declaration `VeIRValidator` cross-checking on cache hits. -/
def evalLeafDeclCode? : Nat → List (VarId × BitVec 64) → Code → Option (BitVec 64)
  | 0, _, _ => none
  | _ + 1, env, .ret v => (env.find? (·.1 == v)).map Prod.snd
  | fuel + 1, env, .letLit dst _ (.word s bv) k =>
    evalLeafDeclCode? fuel ((dst, s.clamp bv) :: env) k
  | fuel + 1, env, .letOp dst _ op args k => do
    let vals ← args.mapM fun a => (env.find? (·.1 == a)).map Prod.snd
    let res ←
      match op, vals with
      | .copy, [a] => some a
      | .add s, [a, b] => some (s.clamp (a + b))
      | .sub s, [a, b] => some (s.clamp (a - b))
      | .mul s, [a, b] => some (s.clamp (a * b))
      | .udiv s, [a, b] =>
        let ca := s.clamp a; let cb := s.clamp b
        some (if cb == 0#64 then 0#64 else s.clamp (ca / cb))
      | .urem s, [a, b] =>
        let ca := s.clamp a; let cb := s.clamp b
        some (if cb == 0#64 then ca else s.clamp (ca % cb))
      | .band s, [a, b] => some (s.clamp (a &&& b))
      | .bor s, [a, b] => some (s.clamp (a ||| b))
      | .bxor s, [a, b] => some (s.clamp (a ^^^ b))
      | .shl s, [a, b] => some (s.clamp ((s.clamp a) <<< (b &&& s.shiftMask64)))
      | .lshr s, [a, b] => some (s.clamp ((s.clamp a) >>> (b &&& s.shiftMask64)))
      | .ashr s, [a, b] => some (s.clamp ((s.signExtendTo64 a).sshiftRight' (b &&& s.shiftMask64)))
      | .eq s, [a, b] => some (if s.clamp a == s.clamp b then 1#64 else 0#64)
      | .ne s, [a, b] => some (if s.clamp a != s.clamp b then 1#64 else 0#64)
      | .ult s, [a, b] => some (if (s.clamp a).ult (s.clamp b) then 1#64 else 0#64)
      | .ule s, [a, b] => some (if (s.clamp a).ule (s.clamp b) then 1#64 else 0#64)
      | .slt s, [a, b] => some (if (s.signExtendTo64 a).slt (s.signExtendTo64 b) then 1#64 else 0#64)
      | .sle s, [a, b] => some (if (s.signExtendTo64 a).sle (s.signExtendTo64 b) then 1#64 else 0#64)
      | .not s, [a] => some (s.clamp (~~~a))
      | .neg s, [a] => some (s.clamp (-a))
      | .zext s1 s2, [a] => some (s2.clamp (s1.clamp a))
      | .sext s1 s2, [a] => some (s2.clamp (s1.signExtendTo64 a))
      | .trunc _ s2, [a] => some (s2.clamp a)
      | .select s, [c, t, e] => some (if c != 0#64 then s.clamp t else s.clamp e)
      | _, _ => none
    evalLeafDeclCode? fuel ((dst, res) :: env) k
  | _, _, _ => none

/-- `VeIRValidator` poison-aware check for a parsed single-block leaf `LLVMFn` against `d : LNIR0.Decl`.
    Probes overshift boundary values (`0`, `1`, `31`, `32`, `63`, `64`, `0x8000000000000000`, `0xFFFFFFFFFFFFFFFF`)
    plus SplitMix64 points: any `.ub`, `.ok .poison`, or word mismatch with `LNIR0` fails closed (`false`). -/
def verifyLeafFnVeIR (d : LNIR0.Decl) (fn : LLVMFn) : Bool := Id.run do
  if fn.blocks.length != 1 then return false
  let retScalar ←
    match d.retTy with
    | .scalar s => pure s
    | _ => return false
  let mut paramScalars : List ScalarTy := []
  for p in d.params do
    match p.ty with
    | .scalar s => paramScalars := paramScalars ++ [s]
    | _ => return false
  let zeroEnv := (d.params.zip paramScalars).map fun (p, s) => (p.id, s.clamp 0#64)
  if (evalLeafDeclCode? 512 zeroEnv d.body).isNone then return false
  let retW := intWidthOfScalar retScalar
  let edgeWords : Array (BitVec 64) :=
    #[0#64, 1#64, 7#64, 31#64, 32#64, 63#64, 64#64, 65#64,
      0x7FFFFFFFFFFFFFFF#64, 0x8000000000000000#64, 0xFFFFFFFFFFFFFFFF#64]
  let mut seed : UInt64 := 0x9E3779B97F4A7C15
  for sampleIdx in [0:64] do
    let mut argWords : List (BitVec 64) := []
    let mut lnirEnv : List (VarId × BitVec 64) := []
    for (p, s) in d.params.zip paramScalars do
      let (rnd, sNext) := splitMix64 seed
      seed := sNext
      let raw : BitVec 64 :=
        if sampleIdx < edgeWords.size then
          edgeWords.getD ((sampleIdx + p.id) % edgeWords.size) 0#64
        else if sampleIdx < 2 * edgeWords.size then
          if p.id % 2 == 0 then edgeWords.getD (sampleIdx % edgeWords.size) 0#64 else 64#64
        else rnd.toBitVec
      let clamped := s.clamp raw
      argWords := argWords ++ [clamped]
      lnirEnv := lnirEnv ++ [(p.id, clamped)]
    match evalLeafDeclCode? 512 lnirEnv d.body, evalVeIRLeafFn fn argWords with
    | some expectedBv, .ok (.bits w gotBv) =>
      if w != retW || clampWidth retW gotBv != retScalar.clamp expectedBv then
        return false
    | _, _ => return false
  return true

/-- Deterministic 64-hex BLAKE3 key over `(compilerVersion, arch, ltoMode, calleeSigs, decl_lnir_repr)`. -/
def declCacheKey (ver : String) (arch : TargetArch) (ltoMode : String)
    (localSigs externSigs : List (String × List LNIRType × LNIRType)) (d : LNIR0.Decl) : String :=
  let used := d.body.callees
  let relLocal := localSigs.filter (fun (n, _, _) => used.contains n || n == d.name)
  let relExtern := externSigs.filter (fun (n, _, _) => used.contains n)
  let preimage :=
    s!"lean-native.decl-ll.v1\nver={ver}\narch={arch.triple}|{arch.dataLayout}\nlto={ltoMode}\n" ++
    s!"local_sigs={reprStr relLocal}\nextern_sigs={reprStr relExtern}\ndecl={reprStr d}"
  blake3Str preimage

def renderSingleDeclLLVMModule? (arch : TargetArch)
    (localSigs externSigs : List (String × List LNIRType × LNIRType))
    (d : LNIR0.Decl) : Option (LLVMFn × List String × LLVMModule) := do
  let (fn, exts) ← lowerDeclToFn localSigs d (externSigs := externSigs)
  let llExterns ← exts.mapM fun sym =>
    match lookupRuntimeShim? sym with
    | some abi => some (toLLVMExtern abi)
    | none =>
      match localSigs.find? (·.1 == sym) <|> externSigs.find? (·.1 == sym) with
      | some (_, pTys, rTy) =>
        some { name := sym, retTy := llvmTypeOfLNIR rTy, paramTys := pTys.map llvmTypeOfLNIR }
      | none => none
  let mod0 : LLVMModule := {
    dataLayout := arch.dataLayout
    triple := arch.triple
    globals := []
    externs := llExterns
    fns := [fn]
  }
  let verified ← verifyModuleRoundtrip mod0
  some (fn, exts, verified)

/-- Zero-TCB verification of a cached single-declaration `.ll` entry:
    1. Re-parses `cachedText` through `LLVMAst.parseModule` + `verifyModuleRoundtrip` (`LLVMAst.Parse`).
    2. Checks `dataLayout`, `triple`, empty `globals`, and single `LLVMFn` signature.
    3. On single-block scalar leaf functions in the `VeIR` subset, runs `verifyLeafFnVeIR`
       (rejecting `.ub`, `.poison`, or any sample output mismatch).
    4. Cross-checks structural equality against `lowerDeclToFn` so CFG / `HeapObj` / call instructions
       and extern sets can never diverge from verified lowering. -/
def verifyCachedDeclLLVM? (arch : TargetArch)
    (localSigs externSigs : List (String × List LNIRType × LNIRType))
    (d : LNIR0.Decl) (cachedText : String) : Option (LLVMFn × List String) := do
  let parsed ← LeanNative.Backend.LLVMAst.parseModule cachedText
  let checked ← verifyModuleRoundtrip parsed
  if checked.dataLayout != arch.dataLayout || checked.triple != arch.triple || !checked.globals.isEmpty then
    none
  else
    match checked.fns with
    | [fn] =>
      let isScalarLeaf :=
        fn.blocks.length == 1 &&
        (match d.retTy with | .scalar _ => true | _ => false) &&
        d.params.all (fun p => match p.ty with | .scalar _ => true | _ => false) &&
        (evalLeafDeclCode? 512 (d.params.map fun p => (p.id, 0#64)) d.body).isSome
      if isScalarLeaf && !verifyLeafFnVeIR d fn then
        none
      else do
        let (expectedFn, expectedExts) ← lowerDeclToFn localSigs d (externSigs := externSigs)
        if fn == expectedFn && checked.externs.map (·.name) == expectedExts then
          some (fn, expectedExts)
        else none
    | _ => none

def declCachePath (cacheDir : System.FilePath) (key : String) : System.FilePath :=
  cacheDir / "decls" / (key.take 2).toString / s!"{key}.ll"

/-- Lower `m : LNIR0.Module` using the zero-TCB per-declaration content-addressed cache, falling back
    fail-closed to fresh `lowerDeclToFn` whenever a cache entry is missing, corrupt, or tampered,
    then applying `ExtAttrs.verifyAnnotatedExtAttrs?` (`verifyModuleRoundtrip`). -/
def emitCachedModuleLLVMExtAttr? (m : LNIR0.Module) (arch : TargetArch := TargetArch.hostDefault)
    (ltoMode : String := "off") (cacheDirOverride? : Option System.FilePath := none) :
    IO (Option (String × DeclCacheStats)) := do
  match arch with
  | .hostUnknown => return none
  | _ =>
    if !hasNoDupStr (m.decls.map (·.name)) then return none
    let disabled ← if cacheDirOverride?.isSome then pure false else cacheDisabled
    let cacheDir ← match cacheDirOverride? with
      | some d => pure d
      | none => resolveCacheDir
    let localSigs := m.decls.map fun d => (d.name, d.params.map (·.ty), d.retTy)
    let mut fns : List LLVMFn := []
    let mut extNames : List String := []
    let mut stats : DeclCacheStats := {}
    for d in m.decls do
      let key := declCacheKey compilerCacheVersion arch ltoMode localSigs m.externSigs d
      let path := declCachePath cacheDir key
      let mut resolved? : Option (LLVMFn × List String) := none
      if !disabled then
        let cachedText? : Option String ← do
          if ← path.pathExists then
            try some <$> IO.FS.readFile path catch _ => pure none
          else
            match ← readRoCasBlob? key with
            | some bs => pure (String.fromUTF8? bs)
            | none => pure none
        if let some cachedText := cachedText? then
          match verifyCachedDeclLLVM? arch localSigs m.externSigs d cachedText with
          | some hit =>
            stats := { stats with declHits := stats.declHits + 1 }
            resolved? := some hit
          | none =>
            stats := { stats with tamperedFallbacks := stats.tamperedFallbacks + 1 }
      let (fn, exts) ←
        match resolved? with
        | some hit => pure hit
        | none =>
          if stats.tamperedFallbacks == 0 || resolved?.isNone then
            if !(← path.pathExists) && !disabled then
              stats := { stats with declMisses := stats.declMisses + 1 }
            else if disabled then
              stats := { stats with declMisses := stats.declMisses + 1 }
          let some (freshFn, freshExts, singleMod) :=
              renderSingleDeclLLVMModule? arch localSigs m.externSigs d
            | return none
          if !disabled then
            try writeFileAtomic path (PP.ppModule singleMod) catch _ => pure ()
          pure (freshFn, freshExts)
      fns := fns ++ [fn]
      for e in exts do
        if !extNames.contains e && !m.decls.any (·.name == e) then
          extNames := extNames ++ [e]
    let mut llExterns : List LLVMExtern := []
    for sym in extNames do
      match lookupRuntimeShim? sym with
      | some abi => llExterns := llExterns ++ [toLLVMExtern abi]
      | none =>
        let some (_, pTys, rTy) := m.externSigs.find? (·.1 == sym) | return none
        llExterns := llExterns ++ [{ name := sym, retTy := llvmTypeOfLNIR rTy, paramTys := pTys.map llvmTypeOfLNIR }]
    let assembled : LLVMModule := {
      dataLayout := arch.dataLayout
      triple := arch.triple
      globals := []
      externs := llExterns
      fns := fns
    }
    let some verified := verifyModuleRoundtrip assembled | return none
    let some annotated := LeanNative.Backend.ExtAttrs.verifyAnnotatedExtAttrs? arch verified | return none
    return some (PP.ppModule annotated, stats)

/-! ## 6. Zero-Trust G10 `Schedule` Certificate CAS (`/v1/cas/certs/{key}`) -/

def scheduleToJson : Schedule → Json
  | .seq => Json.mkObj [("op", .str "seq")]
  | .simd lanes => Json.mkObj [("op", .str "simd"), ("lanes", .num lanes)]
  | .parChunked workers => Json.mkObj [("op", .str "parChunked"), ("workers", .num workers)]
  | .treeReduce workers => Json.mkObj [("op", .str "treeReduce"), ("workers", .num workers)]
  | .gpuGrid blockSize => Json.mkObj [("op", .str "gpuGrid"), ("blockSize", .num blockSize)]
  | .parTasks l r => Json.mkObj [("op", .str "parTasks"), ("left", scheduleToJson l), ("right", scheduleToJson r)]

def decodeScheduleJson? : Nat → Json → Option Schedule
  | 0, _ => none
  | fuel + 1, j => do
    let op ← (j.getObjValAs? String "op").toOption
    match op with
    | "seq" => some .seq
    | "simd" => .simd <$> (j.getObjValAs? Nat "lanes").toOption
    | "parChunked" => .parChunked <$> (j.getObjValAs? Nat "workers").toOption
    | "treeReduce" => .treeReduce <$> (j.getObjValAs? Nat "workers").toOption
    | "gpuGrid" => .gpuGrid <$> (j.getObjValAs? Nat "blockSize").toOption
    | "parTasks" => do
      let l ← (j.getObjVal? "left").toOption >>= decodeScheduleJson? fuel
      let r ← (j.getObjVal? "right").toOption >>= decodeScheduleJson? fuel
      some (.parTasks l r)
    | _ => none

private def planFingerprint : Nat → DataflowPlan → String
  | 0, _ => "depth0"
  | _ + 1, .rangeMap n f => s!"rangeMap({n},{reprStr f})"
  | _ + 1, .rangeReduce n z op =>
    let opTag := match op with
      | .u64Add => "u64Add" | .u64Mul => "u64Mul" | .u64Xor => "u64Xor"
      | .u64Band => "u64Band" | .u64Bor => "u64Bor" | .u64Sub => "u64Sub" | .custom _ => "custom"
    s!"rangeReduce({n},{z},{opTag})"
  | _ + 1, .fusedMapReduce n z f op =>
    let opTag := match op with
      | .u64Add => "u64Add" | .u64Mul => "u64Mul" | .u64Xor => "u64Xor"
      | .u64Band => "u64Band" | .u64Bor => "u64Bor" | .u64Sub => "u64Sub" | .custom _ => "custom"
    s!"fusedMapReduce({n},{z},{reprStr f},{opTag})"
  | _ + 1, .prefixScan n z op =>
    let opTag := match op with
      | .u64Add => "u64Add" | .u64Mul => "u64Mul" | .u64Xor => "u64Xor"
      | .u64Band => "u64Band" | .u64Bor => "u64Bor" | .u64Sub => "u64Sub" | .custom _ => "custom"
    s!"prefixScan({n},{z},{opTag})"
  | fuel + 1, .taskPair l r => s!"taskPair({planFingerprint fuel l},{planFingerprint fuel r})"
  | _ + 1, .zipMapReduce n z l r _ _ => s!"zipMapReduce({n},{z},{reprStr l},{reprStr r})"
  | _ + 1, .seqLoopFallback n z _ => s!"seqLoopFallback({n},{z})"

def scheduleCertKey (plan : DataflowPlan) (hw : HardwareProfile) : String :=
  blake3Str s!"lean-native.g10-schedule.v3|compiler={compilerCacheVersion}|plan={planFingerprint 32 plan}|cores={hw.cpuCores}|gpu={hw.gpuCores}|simd={hw.simdLanes}|ovh={hw.spawnOverheadNs}|cost={hw.elemCostNs}"

def encodeScheduleCertEnvelope (sched : Schedule) : String :=
  (Json.mkObj [
    ("schema", .num 1),
    ("kind", .str "lnir_schedule_cert"),
    ("lean_toolchain", .str Lean.toolchain),
    ("witness", .str (scheduleToJson sched).compress),
    ("metadata", Json.mkObj [("tool", .str "lean-native"), ("version", .str compilerCacheVersion)])
  ]).compress

/-- Zero-Trust `G10` `Schedule` certificate verifier (`WIRE_CONTRACT.md` §2.E):
    parses the envelope and runs `checkScheduleLegal plan facts cand`; returns `none` on any
    schema/parse failure or illegal schedule so callers fall back fail-closed to `.seq`. -/
def verifyScheduleCertEnvelope? (plan : DataflowPlan) (facts : AlgebraicFacts) (rawJson : String) :
    Option Schedule := do
  let j ← (Json.parse rawJson).toOption
  let schema ← (j.getObjValAs? Nat "schema").toOption
  let kind ← (j.getObjValAs? String "kind").toOption
  let tc ← (j.getObjValAs? String "lean_toolchain").toOption
  let metadata ← (j.getObjVal? "metadata").toOption
  let compiler ← (metadata.getObjValAs? String "version").toOption
  if schema != 1 || kind != "lnir_schedule_cert" || tc != Lean.toolchain ||
      compiler != compilerCacheVersion then none
  else do
    let witnessStr ← (j.getObjValAs? String "witness").toOption
    let witnessJson ← (Json.parse witnessStr).toOption
    let cand ← decodeScheduleJson? 32 witnessJson
    if checkScheduleLegal plan facts cand then some cand else none

def certCachePath (cacheDir : System.FilePath) (key : String) : System.FilePath :=
  cacheDir / "certs" / (key.take 2).toString / s!"{key}.json"

/-- Look up or synthesize a `G10` `Schedule` through the zero-trust certificate CAS:
    on cache hit (local or `/v1/cas/certs/{key}`), `checkScheduleLegal` MUST accept the witness;
    any tampered or illegal certificate falls back fail-closed to `.seq`! -/
def resolveCachedSchedule (plan : DataflowPlan) (hw : HardwareProfile)
    (facts : AlgebraicFacts := {}) (cacheDirOverride? : Option System.FilePath := none) :
    IO (Schedule × Bool) := do
  let cacheDir ← match cacheDirOverride? with
    | some d => pure d
    | none => resolveCacheDir
  let key := scheduleCertKey plan hw
  let path := certCachePath cacheDir key
  let raw? : Option String ← do
    if ← path.pathExists then
      try some <$> IO.FS.readFile path catch _ => pure none
    else
      match ← remoteCasGetText? "certs" key with
      | some remoteTxt =>
        try writeFileAtomic path remoteTxt catch _ => pure ()
        pure (some remoteTxt)
      | none => pure none
  if let some raw := raw? then
    match verifyScheduleCertEnvelope? plan facts raw with
    | some legalSched =>
      -- Legality alone says nothing about the current hardware or minimum job size.
      -- Old certificates and external producers must agree with today's checked policy.
      if legalSched = checked plan facts (proposeSchedule plan hw) then
        return (legalSched, true)
      return (.seq, false)
    | none =>
      -- Fail-closed zero-trust fallback to sequential execution on tampered/illegal cached witness!
      return (.seq, false)
  let fresh := checked plan facts (proposeSchedule plan hw)
  let envJson := encodeScheduleCertEnvelope fresh
  try writeFileAtomic path envJson catch _ => pure ()
  remoteCasPutText "certs" key envJson (useZstd := true)
  return (fresh, false)

/-! ## 7. Stage-4 Deterministic Verification & Compilation Receipt CAS (`/v1/cas/receipts/{key}`) -/

private def escJson (s : String) : String :=
  s.foldl (init := "") fun acc c =>
    if c == '"' then acc ++ "\\\""
    else if c == '\\' then acc ++ "\\\\"
    else if c == '\n' then acc ++ "\\n"
    else acc.push c

/-- Canonical Stage-4 receipt key preimage (`WIRE_CONTRACT.md` §2.D):
    `{"schema":1,"tool":...,"tool_version":...,"target_blake3":...,"policy_blake3":...}`. -/
def canonicalStage4KeyPreimage (tool toolVersion targetBlake3 policyBlake3 : String) : String :=
  s!"\{\"schema\":1,\"tool\":\"{escJson tool}\",\"tool_version\":\"{escJson toolVersion}\"," ++
  s!"\"target_blake3\":\"{escJson targetBlake3}\",\"policy_blake3\":\"{escJson policyBlake3}\"}"

def stage4ReceiptKey (toolVersion targetBlake3 policyBlake3 : String) (tool : String := "lean-native") : String :=
  blake3Str (canonicalStage4KeyPreimage tool toolVersion targetBlake3 policyBlake3)

def computePolicyBlake3 (mode : BackendMode) (arch : TargetArch) (ltoMode optFlag : String) : String :=
  blake3Str s!"\{\"arch\":\"{escJson arch.triple}\",\"backend\":\"{mode.asString}\",\"lto_mode\":\"{escJson ltoMode}\",\"opt_flag\":\"{escJson optFlag}\"}"

structure Stage4Receipt where
  receiptKey      : String
  tool            : String := "lean-native"
  toolVersion     : String := compilerCacheVersion
  targetBlake3    : String
  policyBlake3    : String
  status          : String := "pass"
  createdAt       : Nat := 0
  signerPubkeyHex : String := ""
  signatureHex    : String := ""
  summaryJson     : String
  deriving Repr, DecidableEq, Inhabited, BEq

def Stage4Receipt.signingPayload (r : Stage4Receipt) : ByteArray :=
  let canonicalSummary :=
    match (Json.parse r.summaryJson).toOption with
    | some j => j.compress
    | none => r.summaryJson
  (s!"lean-native.stage4-receipt.v1\nkey={r.receiptKey}\ntool={r.tool}\nversion={r.toolVersion}\n" ++
   s!"target={r.targetBlake3}\npolicy={r.policyBlake3}\nstatus={r.status}\ncreated_at={r.createdAt}\n" ++
   s!"summary_blake3={blake3Str canonicalSummary}").toUTF8

def Stage4Receipt.toJson (r : Stage4Receipt) : String :=
  s!"\{\"schema\":1,\"receipt_key\":\"{escJson r.receiptKey}\"," ++
  s!"\"tool\":\"{escJson r.tool}\",\"tool_version\":\"{escJson r.toolVersion}\"," ++
  s!"\"target_blake3\":\"{escJson r.targetBlake3}\",\"policy_blake3\":\"{escJson r.policyBlake3}\"," ++
  s!"\"status\":\"{escJson r.status}\",\"created_at\":{r.createdAt}," ++
  s!"\"signer_pubkey_hex\":\"{escJson r.signerPubkeyHex}\"," ++
  s!"\"signature_hex\":\"{escJson r.signatureHex}\"," ++
  s!"\"summary\":{r.summaryJson}}"

def parseStage4Receipt? (raw : String) : Option Stage4Receipt := do
  let j ← (Json.parse raw).toOption
  let schema ← (j.getObjValAs? Nat "schema").toOption
  if schema != 1 then none
  else do
    let receiptKey ← (j.getObjValAs? String "receipt_key").toOption
    let tool ← (j.getObjValAs? String "tool").toOption
    let toolVersion ← (j.getObjValAs? String "tool_version").toOption
    let targetBlake3 ← (j.getObjValAs? String "target_blake3").toOption
    let policyBlake3 ← (j.getObjValAs? String "policy_blake3").toOption
    let status ← (j.getObjValAs? String "status").toOption
    let createdAt := ((j.getObjValAs? Nat "created_at").toOption).getD 0
    let signerPubkeyHex := ((j.getObjValAs? String "signer_pubkey_hex").toOption).getD ""
    let signatureHex := ((j.getObjValAs? String "signature_hex").toOption).getD ""
    let summaryObj ← (j.getObjVal? "summary").toOption
    some {
      receiptKey := receiptKey
      tool := tool
      toolVersion := toolVersion
      targetBlake3 := targetBlake3
      policyBlake3 := policyBlake3
      status := status
      createdAt := createdAt
      signerPubkeyHex := signerPubkeyHex
      signatureHex := signatureHex
      summaryJson := summaryObj.compress
    }

/-- Fail-closed Stage-4 receipt verification (`WIRE_CONTRACT.md` §2.D):
    checks canonical key derivation, `"pass"` status, and Ed25519 signature against `trustedPubkeyHex`. -/
def verifyStage4Receipt (expectedKey expectedTarget expectedPolicy trustedPubkeyHex : String)
    (r : Stage4Receipt) : Bool :=
  let cleanPub := trustedPubkeyHex.trimAscii.toString.toLower
  if !isValidCasKey expectedKey || !isValidCasKey cleanPub then false
  else if r.receiptKey != expectedKey || r.targetBlake3 != expectedTarget || r.policyBlake3 != expectedPolicy then false
  else if stage4ReceiptKey r.toolVersion r.targetBlake3 r.policyBlake3 r.tool != expectedKey then false
  else if r.status != "pass" || r.signerPubkeyHex.toLower != cleanPub then false
  else
    match hexToBytes? cleanPub, hexToBytes? r.signatureHex with
    | some pub32, some sig64 => Ed25519.verify pub32 r.signingPayload sig64
    | _, _ => false

def signStage4Receipt (seedHex : String) (r : Stage4Receipt) : Option Stage4Receipt := do
  let cleanSeed := seedHex.trimAscii.toString
  if cleanSeed.length != 64 then none
  else do
    let seed32 ← hexToBytes? cleanSeed
    let (pub32, sig64) ← Ed25519.signWithSeed? seed32 r.signingPayload
    some { r with signerPubkeyHex := bytesToLowerHex pub32, signatureHex := bytesToLowerHex sig64 }

def receiptCachePath (cacheDir : System.FilePath) (key : String) : System.FilePath :=
  cacheDir / "receipts" / s!"{key}.json"

def resolveTrustedPubkeyHex : IO String := do
  for v in ["LEAN_NATIVE_TRUSTED_PUBKEY", "TURBO_LEAN_PACK_TRUSTED_PUBKEY"] do
    if let some raw ← IO.getEnv v then
      let t := raw.trimAscii.toString.toLower
      if isValidCasKey t then return t
  return ""

/-- Look up a Stage-4 receipt locally or via `/v1/cas/receipts/{key}` and verify its Ed25519 signature
    against `LEAN_NATIVE_TRUSTED_PUBKEY` / `TURBO_LEAN_PACK_TRUSTED_PUBKEY` fail-closed. -/
def lookupVerifiedStage4Receipt? (targetBlake3 policyBlake3 : String)
    (trustedPubkeyOverride? : Option String := none)
    (cacheDirOverride? : Option System.FilePath := none) : IO (Option Stage4Receipt) := do
  let trustedPub ← match trustedPubkeyOverride? with
    | some k => pure k.trimAscii.toString.toLower
    | none => resolveTrustedPubkeyHex
  if !isValidCasKey trustedPub then return none
  let key := stage4ReceiptKey compilerCacheVersion targetBlake3 policyBlake3
  let cacheDir ← match cacheDirOverride? with
    | some d => pure d
    | none => resolveCacheDir
  let path := receiptCachePath cacheDir key
  let raw? : Option String ← do
    if ← path.pathExists then
      try some <$> IO.FS.readFile path catch _ => pure none
    else
      remoteCasGetText? "receipts" key
  let some raw := raw? | return none
  let some parsed := parseStage4Receipt? raw | return none
  if verifyStage4Receipt key targetBlake3 policyBlake3 trustedPub parsed then
    if !(← path.pathExists) then
      try writeFileAtomic path raw catch _ => pure ()
    return some parsed
  return none

/-- Construct, optionally Ed25519-sign (when `TURBO_LEAN_PACK_SIGNING_KEY` is present), persist to
    `LEAN_NATIVE_CACHE_DIR/receipts/<key>.json` (and optional `receiptOutPath`), and sync to
    `/v1/cas/receipts/<key>`. -/
def emitStage4Receipt (targetBlake3 policyBlake3 : String) (backendRec : BackendReceipt)
    (stats : DeclCacheStats) (receiptOutPath : String := "")
    (cacheDirOverride? : Option System.FilePath := none) : IO Stage4Receipt := do
  let key := stage4ReceiptKey compilerCacheVersion targetBlake3 policyBlake3
  let tsStr := ((← IO.getEnv "LEAN_NATIVE_RECEIPT_TIMESTAMP").getD "0").trimAscii.toString
  let createdAt := tsStr.toNat?.getD 0
  let summaryJson :=
    s!"\{\"backend_receipt\":{backendRec.toJson}," ++
    s!"\"decl_cache_hits\":{stats.declHits},\"decl_cache_misses\":{stats.declMisses}," ++
    s!"\"tampered_cache_fallbacks\":{stats.tamperedFallbacks}}"
  let base : Stage4Receipt := {
    receiptKey := key
    targetBlake3 := targetBlake3
    policyBlake3 := policyBlake3
    status := "pass"
    createdAt := createdAt
    summaryJson := summaryJson
  }
  let finalRec ← match ← IO.getEnv "TURBO_LEAN_PACK_SIGNING_KEY" with
    | some seedHex => pure ((signStage4Receipt seedHex base).getD base)
    | none => pure base
  let jsonText := finalRec.toJson ++ "\n"
  let disabled ← if cacheDirOverride?.isSome then pure false else cacheDisabled
  if !disabled then
    let cacheDir ← match cacheDirOverride? with
      | some d => pure d
      | none => resolveCacheDir
    try writeFileAtomic (receiptCachePath cacheDir key) jsonText catch _ => pure ()
    remoteCasPutText "receipts" key jsonText (useZstd := false)
  if !receiptOutPath.isEmpty then
    writeFileAtomic (System.FilePath.mk receiptOutPath) jsonText
  return finalRec

end LeanNative.Driver.ArtifactCache
