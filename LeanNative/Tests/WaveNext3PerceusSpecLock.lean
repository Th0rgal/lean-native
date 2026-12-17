import LeanNative.Proofs.Continuity.ParsedObjRuntime
import LeanNative.Proofs.Lowering.PerceusCertProofs

namespace LeanNative.Tests.WaveNext3PerceusSpecLock
open LeanNative.Semantics LeanNative.Semantics.LCNFImpure LeanNative.Proofs.Lowering
open LeanNative.Backend.LLVMAst LeanNative.Backend.LLVMLower LeanNative.Backend.TargetIR
open LeanNative.Proofs.Continuity LeanNative.Proofs.Lowering.ObjRel

example {ρ : LEnv} {h : Heap} {m : MonoDecl} {p : PerceusCode}
    (hc : checkPerceusDecl ρ h m p = true) (prog : LProg) :
    ∃ env t, monoInputs ρ h = some env ∧ evalMonoCode env m.body = some t ∧
      LCNFEval prog ρ [] h p.impure (MonoImpureRel t) := perceusCert_sound hc prog

example {m : LLVMModule} (hm : parseModule coreRuntimeShimsLL = some m) :
    ObjShims (moduleObjOracle m) := parsed_obj_shims hm

example (st : LowerState) (d : RegName) (xs : List LeanNative.IR.VarId) (h : xs.length ≥ 256) :
    emitCtorInitSeq st none d 0 xs [] = none := by
  simp only [emitCtorInitSeq, h, ite_true, show ¬ (0 : Nat) ≥ 245 by decide, ite_false]

example : bytes8 (hdrWord 0x12345678 255 244 0xbeef) =
    [.init 0x78#8, .init 0x56#8, .init 0x34#8, .init 0x12#8, .init 0xef#8, .init 0xbe#8,
      .init 255#8, .init 244#8] := by decide

example : let a := allocBase {}
    let m := ({} : ByteMem).writeBytesAt (a + 4) [.init 0xef#8, .init 0xbe#8]
    (allocMemS m 3 7 0).readBytesAt a 8 = bytes8 (hdrWord 1 3 7 0xbeef) := by decide

open PerceusExamples
-- State immediately after `let y := x`, followed by `dec x; use y`.
private def aliases : LEnv := [(y, .ptr 0), (x, .ptr 0)]
example : owned aliases (cell 1) [y, x] = false ∧
    checkPerceusCode aliases (cell 1) (.ret y) (.dec x (.ret y)) = false := by cbv
example : checkPerceusCode aliases (cell 2) (.ret y) (.dec x (.ret y)) = true := by cbv
-- Even a trace that never reads the dangling alias must fail at entry.
example : checkPerceusCode aliases (cell 1) (.ret y) (.ret y) = false := by cbv
-- Incoming heap pointer edge (`.ptr 0` in cell 1's `objs`) + live variable `x -> .ptr 0` has `liveWeight = 2`,
-- so `rc = 1` is rejected while `rc = 2` is accepted.
private def heapEdgeCell (rc : Nat) : Heap := ⟨[(0, ⟨rc, 0, [.imm 5], []⟩), (1, ⟨1, 0, [.ptr 0], []⟩)], 2⟩
example : owned inputs (heapEdgeCell 1) [x] = false ∧
    checkPerceusCode inputs (heapEdgeCell 1) (.ret y) (.dec x (.ret y)) = false := by cbv
example : owned inputs (heapEdgeCell 2) [x] = true ∧
    checkPerceusCode inputs (heapEdgeCell 2) (.ret y) (.dec x (.ret y)) = true := by cbv
example : checkPerceusDecl inputs (cell 1) source target = true := exclusive_reuses.1
example : checkPerceusDecl inputs (cell 2) source target = true := shared_allocates.1

end LeanNative.Tests.WaveNext3PerceusSpecLock
