import LeanNative.Semantics.RV32SymEval

set_option autoImplicit false

namespace LeanNative.Tests.RV32Anf

open LeanNative.RV32Leaf LeanNative.RV32Memory LeanNative.RV32Scalar LeanNative.RV32Permissions
open LeanNative.RV32Anf

private def bVar (n : Nat) : SymByte := SymByte.var (8 * n)

theorem anf_xor_cancel :
    (Anf.xor (Anf.xor (Anf.var 3) (Anf.var 7)) (Anf.var 3)) = Anf.var 7 := by
  decide +kernel

theorem anf_chi_degree2 :
    let a := Anf.var 0
    let b := Anf.var 1
    let c := Anf.var 2
    Anf.and? (Anf.not b) c = some ⟨false, [2], [(1, 2)]⟩ ∧
    (Anf.and? (Anf.not b) c).map (Anf.xor a) = some ⟨false, [0, 2], [(1, 2)]⟩ := by
  decide +kernel

theorem anf_degree3_rejected :
    let ab := Anf.and? (Anf.var 0) (Anf.var 1)
    ab.bind (fun p => Anf.and? p (Anf.var 2)) = none := by
  decide +kernel

theorem anf_quad_cancel :
    let p := Anf.and? (Anf.var 0) (Anf.var 1)
    p.bind (fun q => some (Anf.xor q q)) = some Anf.zero := by
  decide +kernel

theorem symWord_chi_byte :
    let a := SymWord.ofByte (bVar 0)
    let b := SymWord.ofByte (bVar 1)
    let c := SymWord.ofByte (bVar 2)
    let nb := SymWord.evalOp? .xor b (.const 0xffffffff)
    let nbc := nb.bind (fun x => SymWord.evalOp? .and x c)
    let res := nbc.bind (fun x => SymWord.evalOp? .xor a x)
    (res.bind SymWord.toByte?).isSome = true := by
  decide +kernel

theorem symWord_shift_roundtrip :
    let w := SymWord.ofBytes (bVar 0) (bVar 1) (bVar 2) (bVar 3)
    let sh := SymWord.evalOp? .srl w (.const 16)
    (sh.bind SymWord.toByte?) = some (bVar 2) := by
  decide +kernel

private def testLayout : SymLayout :=
  { stackBase := 0x2000, stackDepth := 4, stackWords := 8,
    arenaBase := 0x4000, arenaDepth := 4, arenaBytes := 16 }

theorem testLayout_valid : testLayout.check = true := by decide +kernel

theorem overlapLayout_rejected :
    ({ testLayout with arenaBase := 0x2010 } : SymLayout).check = false := by
  decide +kernel

private def enc32 (w : UInt32) : List UInt8 :=
  [w.toUInt8, (w >>> 8).toUInt8, (w >>> 16).toUInt8, (w >>> 24).toUInt8]

-- Program at 0x1000:
--   lbu x5, 0(x10)      : 0x00054283
--   lbu x6, 1(x10)      : 0x00154303
--   lbu x7, 2(x10)      : 0x00254383
--   xori x6, x6, -1     : 0xfff34313
--   and x6, x6, x7      : 0x00737333
--   xor x5, x5, x6      : 0x0062c2b3
--   sb x5, 3(x10)       : 0x005501a3
private def chiProg : List UInt8 :=
  enc32 0x00054283 ++ enc32 0x00154303 ++ enc32 0x00254383 ++
  enc32 0xfff34313 ++ enc32 0x00737333 ++ enc32 0x0062c2b3 ++
  enc32 0x005501a3

private def initTestSym : SymState :=
  { pc := 0x1000,
    regs := Tree.ofFn 5 (fun r => if r = 10 then .const 0x4000 else if r = 2 then .const 0x2000 else .saved r),
    stack := Tree.ofFn 4 (fun _ => .const 0),
    arena := Tree.ofFn 4 (fun i => if i < 3 then bVar i else SymByte.zero) }

private def chiExpected : SymByte :=
  match (SymByte.xor (bVar 1) (SymByte.ofBits Anf.one Anf.one Anf.one Anf.one Anf.one Anf.one Anf.one Anf.one)).and? (bVar 2) with
  | some bc => SymByte.xor (bVar 0) bc
  | none => SymByte.zero

private def chiCodeFetch : Fetch := fetchTree 0x1000 5 (Tree.ofList 5 chiProg)
private def emptyRomFetch : Fetch := fetchTree 0x8000 1 (Tree.ofList 1 [])

theorem chiProg_scan :
    (match scanSym testLayout chiCodeFetch emptyRomFetch 7 initTestSym with
     | some s' => decide (s'.pc = 0x101c) && decide (s'.arena.get 4 3 = chiExpected)
     | none => false) = true := by
  rfl

-- Negative control 1: symbolic branch rejected (beq x5, x6, 0 = 0x00628063)
private def symBranchProg : List UInt8 :=
  enc32 0x00054283 ++ enc32 0x00154303 ++ enc32 0x00628063

theorem symBranch_rejected :
    scanSym testLayout (fetchTree 0x1000 4 (Tree.ofList 4 symBranchProg)) emptyRomFetch 3 initTestSym = none := by
  rfl

-- Negative control 2: out-of-bounds arena load rejected (lbu x5, 16(x10) = 0x01054283)
theorem oobLoad_rejected :
    scanSym testLayout (fetchTree 0x1000 3 (Tree.ofList 3 (enc32 0x01054283))) emptyRomFetch 1 initTestSym = none := by
  rfl

-- Negative control 3: unaligned word load rejected (lw x5, 1(x10) = 0x00152283)
theorem unalignedWord_rejected :
    scanSym testLayout (fetchTree 0x1000 3 (Tree.ofList 3 (enc32 0x00152283))) emptyRomFetch 1 initTestSym = none := by
  rfl

-- Negative control 4: mutated opcode (or instead of xor at step 6: 0x0062e2b3) mismatches chiExpected
private def chiMutantProg : List UInt8 :=
  enc32 0x00054283 ++ enc32 0x00154303 ++ enc32 0x00254383 ++
  enc32 0xfff34313 ++ enc32 0x00737333 ++ enc32 0x0062e2b3 ++
  enc32 0x005501a3

theorem chiMutant_rejected :
    (match scanSym testLayout (fetchTree 0x1000 5 (Tree.ofList 5 chiMutantProg)) emptyRomFetch 7 initTestSym with
     | some s' => s'.arena.get 4 3 != chiExpected
     | none => true) = true := by
  rfl

end LeanNative.Tests.RV32Anf
