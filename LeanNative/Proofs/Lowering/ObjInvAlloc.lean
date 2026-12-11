import LeanNative.Proofs.Lowering.ObjInv

/-!
# Track B (object lowering 22/n): invariant pieces for the straight-line object simulation

Three facts the straight-line object simulation `sCodeO` needs:
- `ShimDecNA`: the `dec` shim never raises `nextAlloc`, so the allocation budget
  `nextAlloc + budget < 2^63` survives `rcDec`. `rtOracle` and `rtOracleC` both satisfy it.
- `heapAlloc_inv`: allocation keeps `RcBound` and `KeysNodup` and adds at most one cell.
- `projObj_ptrs`: a projected child of a cell is below `nextAddr` under `PtrsBelow`,
  which gives `EnvPtrs` after `projObj`.
-/

namespace LeanNative.Proofs.Lowering.ObjRel

open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Semantics LeanNative.Backend.TargetIR
open LeanNative.Backend.LLVMAst LeanNative.Proofs.Lowering.RcSplit LeanNative.Proofs.Passes.HeapRename

/-- The `dec` shim never raises the allocation pointer. -/
def ShimDecNA (oracle : Oracle) : Prop :=
  ∀ σ lv r, oracle "lean_native_rt_dec" [lv] σ = some r → r.mem.nextAlloc ≤ σ.nextAlloc

theorem rtOracle_shimDecNA : ShimDecNA rtOracle := by
  intro σ lv r H
  cases lv with
  | ptr p =>
    rw [rtOracle_dec_eq] at H
    cases hm : memDecAux decFuel σ p with
    | none => simp [hm] at H
    | some σ' =>
      simp only [hm, Option.map_some, Option.some.injEq] at H; subst H
      exact Nat.le_of_eq ((memDec_nextAlloc decFuel).1 σ p σ' hm)
  | _ => simp [rtOracle] at H

theorem rtOracleC_shimDecNA : ShimDecNA rtOracleC := by
  intro σ lv r H
  rw [rtOracleC_eq (by decide) (by decide)] at H
  exact rtOracle_shimDecNA σ lv r H

/-- Allocation keeps `RcBound` and `KeysNodup`, and adds at most one cell. -/
theorem heapAlloc_inv {h h' : Heap} {tag : Nat} {objs : List Val}
    {scs : List (ScalarTy × BitVec 64)} {v : Val}
    (hA : heapAlloc h tag objs scs = some (v, h')) (hR : RcBound h) (hK : KeysNodup h) :
    RcBound h' ∧ KeysNodup h' ∧ h'.cells.length ≤ h.cells.length + 1 ∧
      h'.nextAddr = h.nextAddr + 1 := by
  unfold heapAlloc at hA
  split at hA
  · simp at hA
  · simp only [Option.some.injEq, Prod.mk.injEq] at hA
    obtain ⟨-, rfl⟩ := hA
    refine ⟨?_, ?_, ?_, rfl⟩
    · intro b ob hb
      have hb' : (h.writeCell h.nextAddr
          { rc := 1, tag := tag, objs := objs, scalars := scs }).lookup? b = some ob := hb
      rcases (lookup_writeCell_iff _ _ _ _ _ (Nat.le_refl 1)).1 hb' with ⟨-, rfl⟩ | ⟨-, hl⟩
      · show (1 : Nat) < 2 ^ 64; decide
      · exact hR b ob hl
    · unfold KeysNodup at hK ⊢
      simp only [Heap.writeCell, List.map_cons, List.nodup_cons]
      refine ⟨?_, ?_⟩
      · simp [List.mem_map, List.mem_filter]
      · exact (List.filter_sublist.map Prod.fst).nodup hK
    · show (List.filter _ h.cells).length + 1 ≤ h.cells.length + 1
      exact Nat.succ_le_succ (List.length_filter_le _ _)

/-- A child projected out of a live cell lies below `nextAddr`. -/
theorem projObj_ptrs {h : Heap} {idx : Nat} {vs : List Val} {v : Val}
    (hP : PtrsBelow h) (hE : evalPrimOp (.projObj idx) vs h = some v) :
    ∀ c, v = .ptr c → c < h.nextAddr := by
  intro c hc; subst hc
  match vs, hE with
  | [.ptr a], hE =>
    simp only [evalPrimOp] at hE
    cases hl : h.lookup? a with
    | none => simp [hl] at hE
    | some o =>
      simp only [hl, Option.bind_some] at hE
      exact (hP a o hl).2 c (List.mem_of_getElem? hE)

end LeanNative.Proofs.Lowering.ObjRel
