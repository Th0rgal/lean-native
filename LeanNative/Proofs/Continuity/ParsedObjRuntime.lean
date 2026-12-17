import LeanNative.Proofs.Continuity.RuntimeShimLLVMProofs
import LeanNative.Proofs.Continuity.ObjInterproc
import LeanNative.Proofs.Lowering.ObjWitness

namespace LeanNative.Proofs.Continuity
open LeanNative.Backend.TargetIR LeanNative.Backend.LLVMAst LeanNative.Backend.LLVMLower
open LeanNative.Proofs.Lowering.LowerSim LeanNative.Proofs.Lowering.ObjRel
open LeanNative.Semantics LeanNative.IR LeanNative.Backend.ExtAttrs

/-! A restricted ByteMem interpreter for the normalized object instruction sequences.
It uses mathematical byte addresses, including in the unconditional setter frame clauses.
The parsed LLVM IR models `<lean/lean.h>` inline `lean_alloc_ctor`, `lean_set_st_header`
and the single-threaded `lean_dec_ref` fast path. The axiomatized fresh-block contract for
`@lean_alloc_object(i64)` is realized by a bump model. Packed updates preserve arbitrary
concrete bytes at +4..+5, which LEAN_MIMALLOC leaves uninitialized. Cold release is modeled
by a bounded child walk. `runtime/lean_native_rt.c` delegates to `libleanshared` at link time;
neither the linked forwarders nor recursive `lean_del_object` are verified here.
Other scalar widths use the little-endian helpers in ObjScalar and ObjScalarSet. -/

private def fieldOp (ty : LLVMType) (write : Bool) : Oracle := fun _ args σ =>
  match ty, write, args with
  | .ptr 0, false, [.ptr p, .bits .i32 i] =>
    (decode8 (σ.readBytesAt (p.toNat + 8 + 8 * i.toNat) 8)).map fun w => ⟨some (.ptr w), σ⟩
  | .ptr 0, true, [.ptr p, .bits .i32 i, .ptr q] =>
    some ⟨none, σ.writeBytesAt (p.toNat + 8 + 8 * i.toNat) (bytes8 q)⟩
  | .int .i8, false, _ => getSc .i64 8 args σ
  | .int .i8, true, _ => setSc 8 args σ
  | _, _, _ => none

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

private def runObjectBody (blocks : List LLVMBlock) : Oracle :=
  match blocks with
  | [⟨"entry", [], [.zext "count" .i32 (.reg "1") .i64, .zext "scalar" .i32 (.reg "2") .i64,
      .mul "fields" .none .i64 (.reg "count") stride,
      .add "base" .none .i64 (.reg "fields") header,
      .add "size" .none .i64 (.reg "base") (.reg "scalar"),
      .call (some "p") (.ptr 0) "lean_alloc_object" [(.int .i64, .reg "size")] .ccc none [],
      .store false (.int .i32) initial (.reg "p") 4 0,
      .trunc "other" .i32 (.reg "1") .i8, .trunc "tag" .i32 (.reg "0") .i8,
      .getelementptr "p6" true (.int .i8) (.reg "p") [(.i64, off6)] 0,
      .getelementptr "p7" true (.int .i8) (.reg "p") [(.i64, off7)] 0,
      .store false (.int .i8) (.reg "other") (.reg "p6") 1 0,
      .store false (.int .i8) (.reg "tag") (.reg "p7") 1 0], .ret (some (.ptr 0, .reg "p"))⟩] =>
    if stride != .constInt .i64 8#64 || header != stride || initial != .constInt .i32 1#32 ||
       off6 != .constInt .i64 6#64 || off7 != .constInt .i64 7#64 then fun _ _ _ => none else
    fun _ args σ => match args with
    | [.bits .i32 tag, .bits .i32 k, .bits .i32 sz] =>
      some ⟨some (.ptr (BitVec.ofNat 64 (allocBase σ))), allocMemS σ k.toNat tag.toNat sz.toNat⟩
    | _ => none
  | ⟨"entry", [], [.ptrtoint "addr" 0 (.reg "0") .i64, .trunc "odd" .i64 (.reg "addr") .i1],
      .condBr (.reg "odd") "done" "heap"⟩ :: rest =>
    match rest with
    | [⟨"heap", [], [.load "rc" false (.int .i32) (.reg "0") 4 0,
        .add "next" .none .i32 (.reg "rc") delta,
        .store false (.int .i32) (.reg "next") (.reg "0") 4 0], .br "done"⟩,
        ⟨"done", [], [], .ret none⟩] =>
      if delta != .constInt .i32 1#32 then fun _ _ _ => none else
      fun _ args σ => match args with
      | [.ptr p] => if p.toNat % 2 = 1 then some ⟨none, σ⟩ else
        match decode8 (σ.readBytesAt p.toNat 8) with
        | some r => some ⟨none, σ.writeBytesAt p.toNat (bytes8 (hdrWord (hdrRc r + 1) (hdrOther r) (hdrTag r) (hdrMid r)))⟩
        | none => none
      | _ => none
    | [⟨"heap", [], [.load "rc" false (.int .i32) (.reg "0") 4 0,
        .icmp "last" .eq (.int .i32) (.reg "rc") limit],
        .condBr (.reg "last") "release" "shared"⟩,
        ⟨"shared", [], [.sub "next" .none .i32 (.reg "rc") delta,
        .store false (.int .i32) (.reg "next") (.reg "0") 4 0], .br "done"⟩,
        ⟨"release", [], [.call none .void "lean_dec_ref_cold" [(.ptr 0, .reg "0")] .ccc none []], .br "done"⟩,
        ⟨"done", [], [], .ret none⟩] =>
      if limit != .constInt .i32 1#32 || delta != limit then fun _ _ _ => none else
      fun _ args σ => match args with
      | [.ptr p] => (memDecAux decFuel σ p).map fun m => ⟨none, m⟩
      | _ => none
    | _ => fun _ _ _ => none
  | [⟨"entry", [], [.getelementptr "2" true (.struct [.struct [.int .i32, .int .i32], .array 0 (.ptr 0)])
        (.reg "0") [(.i64, zero), (.i32, one)] 0,
        .zext "3" .i32 (.reg "1") .i64, .getelementptr "4" true ty (.reg "2") [(.i64, .reg "3")] 0,
        .load "5" false t (.reg "4") 8 0], .ret (some (u, .reg "5"))⟩] =>
    if zero = .constInt .i64 0#64 ∧ one = .constInt .i32 1#32 ∧ t = u ∧
      t = (if ty = .ptr 0 then .ptr 0 else .int .i64) then fieldOp ty false else fun _ _ _ => none
  | [⟨"entry", [], [.getelementptr "3" true (.struct [.struct [.int .i32, .int .i32], .array 0 (.ptr 0)])
        (.reg "0") [(.i64, zero), (.i32, one)] 0,
        .zext "4" .i32 (.reg "1") .i64, .getelementptr "5" true ty (.reg "3") [(.i64, .reg "4")] 0,
        .store false t (.reg "2") (.reg "5") 8 0], .ret none⟩] =>
    if zero = .constInt .i64 0#64 ∧ one = .constInt .i32 1#32 ∧
      t = (if ty = .ptr 0 then .ptr 0 else .int .i64) then fieldOp ty true else fun _ _ _ => none
  | _ => fun _ _ _ => none

def moduleObjOracle (m : LLVMModule) : Oracle := fun f =>
  if ["lean_native_rt_alloc_ctor", "lean_native_rt_inc", "lean_native_rt_dec", "lean_native_rt_ctor_get",
      "lean_native_rt_ctor_set", "lean_native_rt_ctor_get_uint64", "lean_native_rt_ctor_set_uint64"].contains f then
    match m.fns.find? (·.name == f) with
    | some fn => runObjectBody fn.blocks f
    | none => fun _ _ => none
  else rtOracleC f

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem parsed_obj_shims {m : LLVMModule} (hm : parseModule coreRuntimeShimsLL = some m) :
    ObjShims (moduleObjOracle m) := by
  rw [coreRuntimeShimsLL_parses] at hm
  cases hm
  obtain ⟨a, b, c, d, e, f, g, i, j⟩ := rtOracleC_objShims
  refine ⟨a, b, ?_, ?_, e, f, g, ?_, j⟩
  · intro φ h σ addr o lv idx v H hv hl hi hi31
    obtain ⟨p, hp, rfl⟩ := hv
    exact c φ h σ addr o (.ptr p) idx v H ⟨p, hp, rfl⟩ hl hi hi31
  · intro φ h σ addr o lv off s r sym w H hv hl hoff hr h31 hs
    have eq : moduleObjOracle coreRuntimeShimsMod sym = rtOracleC sym := by
      cases s <;> simp [ctorGetScalarShim?] at hs <;> obtain ⟨rfl, rfl⟩ := hs <;> rfl
    rw [eq]; exact d φ h σ addr o lv off s r sym w H hv hl hoff hr h31 hs
  · intro σ p off s sym w v hs hoff
    have eq : moduleObjOracle coreRuntimeShimsMod sym = rtOracleC sym := by
      cases s <;> simp [ctorSetScalarShim?] at hs <;> obtain ⟨rfl, rfl⟩ := hs <;> rfl
    rw [eq]; exact i σ p off s sym w v hs hoff

theorem sipRoundBoxed_parsed_runtime :
    ∃ runtime llText llEmit fnBoxed,
      parseModule coreRuntimeShimsLL = some runtime ∧
      emitModuleLLVMExtAttr? sipRoundRawModule .x86_64 = some llText ∧
      parseModule llText = some llEmit ∧
      llEmit.fns.find? (·.name == "l_sipRoundV1___boxed") = some fnBoxed ∧
      ∀ (v0 v1 : UInt64) (φ : AddrMap) (mem : ByteMem)
        (globals : List (GlobalSym × BitVec 64)) (p0 p1 : LLVMVal),
        let h0 := twoBoxedHeap v0.toBitVec v1.toBitVec
        VRel φ .obj (.ptr 0) p0 → VRel φ .obj (.ptr 1) p1 → HeapMemS φ h0 mem → HInv h0 →
        mem.nextAlloc + 4096 < 2 ^ 63 → ∀ (k : Nat), 16384 ≤ k →
          ∃ entry σ lv mem' v' h' φ', fnBoxed.blocks = [entry] ∧
            bindArgs { mem := mem, globals := globals } fnBoxed.params [p0, p1] = some σ ∧
            (∀ j, execBlockBy (RC (moduleObjOracle runtime) llEmit k) fnBoxed (j + 1) σ entry =
              .returned (some lv) mem') ∧
            denote h' v' = some (.node 0 [] [(.i64, (sipRoundV1Spec v0 v1).toBitVec)]) ∧
            VRel φ' .obj v' lv ∧ HeapMemS φ' h' mem' := by
  obtain ⟨text, ll, fn, he, hp, hf, run⟩ := sipRoundV1Boxed_emitted_llvm_bytemem_correct
  exact ⟨_, text, ll, fn, coreRuntimeShimsLL_parses, he, hp, hf, run (parsed_obj_shims coreRuntimeShimsLL_parses)⟩

end LeanNative.Proofs.Continuity
