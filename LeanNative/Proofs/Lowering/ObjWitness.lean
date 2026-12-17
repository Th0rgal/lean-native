import LeanNative.Proofs.Lowering.ObjPipe

/-!
# Track B (object lowering 28/n): non-vacuity of `pipeline_lower_sim_fn_obj_mem`

The two real declarations `swarZeroByte` and its boxed wrapper `swarZeroByte___boxed`, as ingested from
`benchmarks/Wave3Dogfood/JsonTape.lean`, form the module `swzMod`. `pipeLowerFnObjOK` holds for the
wrapper by `decide`. With `rtOracleC`, the one-object heap `swzHeap` (a boxed `UInt64` holding `0`) and
the concrete byte memory `swzMem` laying it out at address 4096, every hypothesis of
`pipeline_lower_sim_fn_obj_mem` is discharged, so its conclusion is not vacuous: the lowered wrapper
returns a pointer to a fresh boxed `0x8080808080808080`.
-/

namespace LeanNative.Proofs.Lowering.ObjRel

open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Semantics LeanNative.Backend.TargetIR
open LeanNative.Backend.LLVMAst LeanNative.Backend.LLVMLower LeanNative.Proofs.Lowering.LowerSim
open LeanNative.Transform LeanNative.Proofs.Passes.ModRefines LeanNative.Proofs.Passes.Own
open LeanNative.Proofs.Passes.InlOwn LeanNative.Proofs.Passes.HeapRename LeanNative.Proofs.Passes.ValNorm

/-- `swarZeroByte (w : UInt64) : UInt64`, as ingested. -/
def swzD : Decl := { name := "l___private_JsonTape_0__Wave3Dogfood_Json_swarZeroByte", params := [{ id := 0, name := "w", ty := (LeanNative.IR.LNIRType.scalar (LeanNative.IR.ScalarTy.i64)), borrow := false }], retTy := (LeanNative.IR.LNIRType.scalar (LeanNative.IR.ScalarTy.i64)), body := (.letLit 1 (LeanNative.IR.LNIRType.scalar (LeanNative.IR.ScalarTy.i64)) (LeanNative.IR.LNIR0.Lit.word (LeanNative.IR.ScalarTy.i64) 0x0101010101010101#64) (.letOp 2 (LeanNative.IR.LNIRType.scalar (LeanNative.IR.ScalarTy.i64)) (LeanNative.IR.LNIR0.PrimOp.sub (LeanNative.IR.ScalarTy.i64)) [0, 1] (.letOp 3 (LeanNative.IR.LNIRType.scalar (LeanNative.IR.ScalarTy.i64)) (LeanNative.IR.LNIR0.PrimOp.not (LeanNative.IR.ScalarTy.i64)) [0] (.letOp 4 (LeanNative.IR.LNIRType.scalar (LeanNative.IR.ScalarTy.i64)) (LeanNative.IR.LNIR0.PrimOp.band (LeanNative.IR.ScalarTy.i64)) [2, 3] (.letLit 5 (LeanNative.IR.LNIRType.scalar (LeanNative.IR.ScalarTy.i64)) (LeanNative.IR.LNIR0.Lit.word (LeanNative.IR.ScalarTy.i64) 0x8080808080808080#64) (.letOp 6 (LeanNative.IR.LNIRType.scalar (LeanNative.IR.ScalarTy.i64)) (LeanNative.IR.LNIR0.PrimOp.band (LeanNative.IR.ScalarTy.i64)) [4, 5] (.ret 6))))))), recursive := false }

/-- `swarZeroByte___boxed (w : obj) : obj`, as ingested. -/
def swzB : Decl := { name := "l___private_JsonTape_0__Wave3Dogfood_Json_swarZeroByte___boxed", params := [{ id := 0, name := "w", ty := (LeanNative.IR.LNIRType.obj), borrow := false }], retTy := (LeanNative.IR.LNIRType.obj), body := (.letOp 1 (LeanNative.IR.LNIRType.scalar (LeanNative.IR.ScalarTy.i64)) (LeanNative.IR.LNIR0.PrimOp.projScalar 0 (LeanNative.IR.ScalarTy.i64)) [0] (.rcDec 0 1 (.call 2 (LeanNative.IR.LNIRType.scalar (LeanNative.IR.ScalarTy.i64)) "l___private_JsonTape_0__Wave3Dogfood_Json_swarZeroByte" [1] (.alloc 3 0 [] [(2, LeanNative.IR.ScalarTy.i64)] (.ret 3))))), recursive := false }

def swzMod : Module := { moduleName := "JsonTape.swz", decls := [swzD, swzB] }

set_option maxRecDepth 65536 in
theorem swz_pipeLowerFnObjOK :
    pipeLowerFnObjOK (fun _ _ => ([], false)) swzMod [swzD.name, swzB.name] swzB.name = true := by
  unfold pipeLowerFnObjOK; rw [← optimizeModuleCore_eq]; decide +kernel

/-- `allocBudget` is small on the fragment, so the room hypothesis is checkable without knowing the
    optimized body. -/
theorem allocBudget_lt {ok : String → Bool} : ∀ c, sCodeO ok c = true → allocBudget c < 2 ^ 32
  | .ret _, _ => by simp [allocBudget]
  | .letLit _ _ l k, h => by
    cases l <;> simp only [sCodeO, Bool.false_eq_true] at h
    exact allocBudget_lt k h
  | .letOp _ _ _ _ k, h => by
    simp only [sCodeO, Bool.and_eq_true] at h
    exact allocBudget_lt k h.2
  | .rcDec _ _ k, h => allocBudget_lt k h
  | .call _ _ _ _ k, h => by
    simp only [sCodeO, Bool.and_eq_true] at h
    exact allocBudget_lt k h.2
  | .alloc _ _ objs scs _, h => by
    simp only [sCodeO, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [allocBudget]; omega
  | .reuse .., h | .rcInc .., h | .cases .., h | .jp .., h | .jmp .., h | .guard .., h | .unreachable, h => by
    simp [sCodeO] at h

/-- The boxed input word. -/
def swzW : BitVec 64 := 0x4142004344454600#64
/-- `swarZeroByte swzW`: the high bit of every zero byte. -/
def swzR : BitVec 64 := 0x0000800000000080#64

def swzCell : HeapObj := { rc := 1, tag := 0, objs := [], scalars := [(.i64, swzW)] }
/-- One live boxed `UInt64` at heap address 0. -/
def swzHeap : Heap := { cells := [(0, swzCell)], nextAddr := 1 }
def swzEnv : VarEnv := VarEnv.bind [] 0 (.ptr 0)
/-- Heap address 0 sits at byte address 4096. -/
def swzφ : AddrMap := fun _ => 4096
/-- The cell laid out at 4096: `rc = 1`, no object fields, then the 8-byte scalar. -/
def swzMem : ByteMem :=
  { (ByteMem.empty.writeBytesAt 4096 (bytes8 1#64 ++ encodeLE 8 swzW.toNat)) with nextAlloc := 4112 }
/-- The heap after the wrapper: the input cell is freed and the result cell is fresh. -/
def swzHeapOut : Heap := { cells := [(1, { rc := 1, tag := 0, objs := [], scalars := [(.i64, swzR)] })], nextAddr := 2 }
/-- The observable result: a fresh boxed `swzR`. -/
def swzQ : Val → Heap → Prop := fun v h => denote h v = some (.node 0 [] [(.i64, swzR)])

theorem swz_obsClosed : ObsClosed [] swzQ := by
  intro v1 h1 v2 h2 hE hQ
  simp only [ObsEquiv, observe, List.map_nil, Prod.mk.injEq, and_true] at hE
  unfold swzQ at *; rw [← hE]; exact hQ

theorem swz_lookup {a : Addr} {o : HeapObj} (h : swzHeap.lookup? a = some o) : a = 0 ∧ o = swzCell := by
  unfold Heap.lookup? swzHeap at h
  by_cases ha : a = 0
  · subst ha; simp [swzCell] at h; exact ⟨rfl, h.symm⟩
  · have hb : (0 == a) = false := beq_eq_false_iff_ne.mpr (Ne.symm ha)
    simp [List.find?, hb] at h

theorem swz_adm : pipeOwnAdm swzB.name swzB.params [] swzEnv swzHeap := by
  have hWF : HeapWF swzHeap := by
    refine ⟨fun c hc => ?_, by simp [KeysNodup, swzHeap], fun a ha => ?_, fun a o ho b hb => ?_⟩
    · simp [swzHeap] at hc; subst hc; simp [swzCell]
    · cases h : swzHeap.lookup? a with
      | none => simp [Heap.isLive, h] at ha
      | some o => obtain ⟨rfl, -⟩ := swz_lookup h; simp [swzHeap]
    · obtain ⟨-, rfl⟩ := swz_lookup ho; simp [swzCell] at hb
  have hP : ∀ x a, swzEnv.lookup? x = some (.ptr a) → a < swzHeap.nextAddr := by
    intro x a hx
    by_cases h0 : x = 0
    · subst h0; simp [swzEnv, VarEnv.bind, VarEnv.lookup?] at hx; subst hx; simp [swzHeap]
    · simp [swzEnv, VarEnv.bind, VarEnv.lookup?, List.find?, Ne.symm h0] at hx
  refine ⟨⟨⟨hWF, hP, by simp, [], ⟨hWF.1, hWF.2.1, fun a => ?_⟩, by simp, by simp [swzB], by simp [swzB],
    by simp [swzB, swzEnv, VarEnv.bind, VarEnv.lookup?, ObjShaped]⟩,
    fun c o ho v hv => by obtain ⟨-, rfl⟩ := swz_lookup ho; simp [swzCell] at hv,
    fun x hx => ?_, by simp [swzB, swzEnv, VarEnv.bind, VarEnv.lookup?]⟩,
    hWF, hP, by simp, fun p hp => ?_, fun c hc v hv => ?_⟩
  · by_cases h0 : a = 0
    · subst h0; simp [ownedVals, swzB, swzEnv, VarEnv.bind, VarEnv.lookup?, pc, refs, refsL, rcOf, swzHeap,
        swzCell, Heap.lookup?]
    · simp [ownedVals, swzB, swzEnv, VarEnv.bind, VarEnv.lookup?, pc, refs, refsL, rcOf, swzHeap, swzCell,
        Heap.lookup?, List.find?, Ne.symm h0]
  · simp [swzB] at hx
    simp [swzEnv, VarEnv.bind, VarEnv.lookup?, List.find?, Ne.symm hx]
  · simp [swzEnv, VarEnv.bind] at hp; rcases hp with rfl; simp [Passes.ValNorm.ValNorm]
  · simp [swzHeap] at hc; subst hc; simp [swzCell] at hv

theorem swz_omni :
    OmniEval (progOf (fun _ _ _ _ => False) swzMod) swzEnv [] swzHeap swzB.body swzQ := by
  refine OmniEval.letOp rfl rfl ?_
  refine OmniEval.rcDec (h' := { nextAddr := 1 }) rfl
    (by simp [heapRcDec, swzHeap, swzCell, Heap.lookup?, heapRcDecAux, heapRcDecList, Heap.eraseCell]) ?_
  refine OmniEval.callInternal (d := swzD) rfl rfl rfl (Qmid := fun v h => v = .word .i64 swzR ∧ h = { nextAddr := 1 })
    ?_ ?_
  · refine OmniEval.letLit ?_
    refine OmniEval.letOp rfl rfl ?_
    refine OmniEval.letOp rfl rfl ?_
    refine OmniEval.letOp rfl rfl ?_
    refine OmniEval.letLit ?_
    refine OmniEval.letOp rfl rfl ?_
    exact OmniEval.ret rfl rfl ⟨by decide, rfl⟩
  · rintro v hm ⟨rfl, rfl⟩
    refine OmniEval.alloc (h' := swzHeapOut) rfl rfl rfl ?_
    exact OmniEval.ret rfl rfl (by simp [swzQ, denote, denoteAux, denoteListAux, swzHeapOut, Heap.lookup?])

theorem swz_heapMemS : HeapMemS swzφ swzHeap swzMem := by
  refine ⟨⟨fun a o ho => ?_, fun a b oa ob ha hb hab => ?_, fun a o ho => ?_, fun a o ho => ?_⟩,
    fun a o ho => ?_, fun a b oa ob ha hb hab => ?_⟩
  all_goals first
    | (obtain ⟨rfl, rfl⟩ := swz_lookup ha; obtain ⟨rfl, rfl⟩ := swz_lookup hb; exact absurd rfl hab)
    | obtain ⟨rfl, rfl⟩ := swz_lookup ho
  · decide
  · refine ⟨1#64, by decide, by decide, by decide, by decide, fun i v hv => by simp [swzCell] at hv⟩
  · decide
  · exact ⟨by decide, by decide, by decide, trivial⟩

theorem swz_hInv : HInv swzHeap := by
  refine ⟨fun b o ho => ?_, fun a o ho => ?_, by simp [KeysNodup, swzHeap], by simp [swzHeap, decFuel]⟩
  · obtain ⟨rfl, rfl⟩ := swz_lookup ho; exact ⟨by decide, by simp [swzCell]⟩
  · obtain ⟨rfl, rfl⟩ := swz_lookup ho; decide

theorem rtOracleC_objShims : ObjShims rtOracleC := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := rtOracleC_all
  exact ⟨h1, h2, rtOracleC_shimProj, h5, h7, h3, h4, h6, rtOracleC_shimDecNA⟩

/-- **Non-vacuity of `pipeline_lower_sim_fn_obj_mem` on a real declaration.** For the boxed wrapper
    `swarZeroByte___boxed` of `JsonTape`, every hypothesis is discharged with the runtime-shim oracle
    `rtOracleC`, the one-object heap `swzHeap` and the byte memory `swzMem`. The lowered function, run
    from `swzMem` on the pointer `4096`, returns a pointer to a fresh boxed `swzR` and leaves the memory
    related to the final heap. -/
theorem swz_end_to_end :
    ∃ ll llfn, lowerModuleChecked (subOf (optimizeModule swzMod).1
        (closeOver swzB.name (optimizeModule swzMod).1)) = some ll ∧
      ll.fns.find? (·.name == swzB.name) = some llfn ∧
      ∀ k, ∃ entry σ lv mem' v h' φ', llfn.blocks = [entry] ∧
        bindArgs { mem := swzMem, globals := [] } llfn.params [.ptr (BitVec.ofNat 64 4096)] = some σ ∧
        (∀ j, execBlockBy (RC rtOracleC ll k) llfn (j + 1) σ entry = .returned (some lv) mem') ∧
        swzQ v h' ∧ ValRel φ' v lv ∧ HeapMemS φ' h' mem' := by
  obtain ⟨ll, hl, H⟩ := pipeline_lower_sim_fn_obj_mem (ext := fun _ _ _ _ => False) [swzD.name, swzB.name] swzB.name
    LeanNative.Proofs.Passes.UnboxSim.extRename_false LeanNative.Proofs.Passes.WordPeepholePass.extNorm_false
    (fun _ _ _ _ _ hF _ => hF.elim) (fun _ _ _ _ _ _ hF _ => hF.elim) swz_pipeLowerFnObjOK rtOracleC_objShims
  obtain ⟨d', llfn, hd', -, hll, hk⟩ := H swzB [] swzEnv swzHeap swzQ [.ptr 0] [.ptr (BitVec.ofNat 64 4096)] swzφ rfl
    swz_adm swz_obsClosed rfl ⟨⟨_, rfl, rfl⟩, trivial⟩ (fun c hc => by simp at hc; subst hc; simp [swzHeap])
    swz_omni
  have hB : sCodeO (fun _ => false) d'.body = true := by
    have := swz_pipeLowerFnObjOK
    simp only [pipeLowerFnObjOK, Bool.and_eq_true] at this
    have h2 := this.2; rw [hd'] at h2; exact h2
  have hR : swzMem.nextAlloc + allocBudget d'.body < 2 ^ 63 := by
    have := allocBudget_lt _ hB; simp only [swzMem]; omega
  refine ⟨ll, llfn, hl, hll, fun k => ?_⟩
  obtain ⟨entry, σ, lv, mem', v, ty, h', φ', he, hb, hx, hq, hv, hm, -⟩ := hk k swzMem [] swz_heapMemS swz_hInv hR
  refine ⟨entry, σ, lv, mem', v, h', φ', he, hb, hx, hq, ?_, hm⟩
  cases ty with
  | obj => exact hv
  | scalar s =>
    cases v <;> simp [VRel, ValLL] at hv <;> simp [swzQ, denote, denoteAux] at hq
  | unit =>
    cases v <;> simp [VRel, ValLL] at hv <;> simp [swzQ, denote, denoteAux] at hq

end LeanNative.Proofs.Lowering.ObjRel
