import LeanNative.Proofs.Lowering.LowerJPSubst
import LeanNative.Proofs.Lowering.LowerLabels

/-!
# Track B: Join-Point CFG, Deferred-JP Drain & `attachJPPhis` Invariants (`LowerJPBlocks`)

Extends the scalar lowering fragment from tree-shaped `tCode` / `tCodeD` to `jCode`:
non-recursive lexically scoped `.jp` / `.jmp` DAGs plus scalar `.cases` with optional default arms.

This file establishes:
1. `jCode`, `jAlts`, `tCodeD_jCode`, `jCode_lf`, and the static block-step fuel bound `jFuel`.
2. `jCode_cfg_inv`: structural, label (`LP`), `phis = []`, and incoming-edge `Sublist` invariants
   for `lowerCodeCFG`.
3. `drain_inv` and `drain_elaborates_of_false`: invariants of `drainDeferredJPs`, discharging
   `(st2.blocks.map (·.label)).Nodup` and `(info.incoming.map Prod.fst).Nodup` for every JP.
4. `attachJPPhis_inv` and `jCode_decl_labels`: `LabelsNodup fn` for every `jCode` declaration,
   preservation of non-JP blocks, exact `phi`-block structure for elaborated JPs, and `commitPhis`
   environment establishment (`commitJPPhis_env`).
-/

namespace LeanNative.Proofs.Lowering.LowerSim

open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Backend.LLVMAst LeanNative.Backend.LLVMLower
open LeanNative.Semantics LeanNative.Backend.TargetIR

/-! ## 1. The `jCode` fragment and static block-fuel bound `jFuel` -/

mutual
/-- Scalar code with default `cases` arms and non-recursive lexically scoped `.jp`/`.jmp`. -/
def jCode (cl : String → Bool) (tp : LNIRType → Bool)
    (active : List (JoinPointId × List LNIRType)) : Code → Bool
  | .ret _ => true
  | .letLit _ ty (.word _ _) k => tp ty && jCode cl tp active k
  | .letLit _ ty .unit k => tp ty && jCode cl tp active k
  | .letOp _ ty op args k => opOK op args && tp ty && jCode cl tp active k
  | .guard g f r => gSimple g && jCode cl tp active f && jCode cl tp active r
  | .cases _ alts none => !alts.isEmpty && jAlts cl tp active alts
  | .cases _ alts (some c) => !alts.isEmpty && jAlts cl tp active alts && jCode cl tp active c
  | .call _ ty f _ k => cl f && tp ty && ty != .unit && !f.startsWith "lean_native_rt_" && jCode cl tp active k
  | .jp id ps body k =>
    let shadowed := active.filter (·.1 != id)
    hasNoDupNat (ps.map (·.id)) && ps.all (fun p => tp p.ty) &&
      jCode cl tp shadowed body && jCode cl tp ((id, ps.map (·.ty)) :: shadowed) k
  | .jmp id args =>
    match active.find? (·.1 == id) with
    | some (_, ptys) => ptys.length == args.length
    | none => false
  | _ => false

def jAlts (cl : String → Bool) (tp : LNIRType → Bool)
    (active : List (JoinPointId × List LNIRType)) : List (Alt Code) → Bool
  | [] => true
  | .litAlt (.word _ _) b :: r => jCode cl tp active b && jAlts cl tp active r
  | _ :: _ => false
end

theorem jAlts_w {cl tp active} : ∀ alts, jAlts cl tp active alts = wAlts (jCode cl tp active) alts
  | [] => rfl
  | .litAlt (.word _ _) b :: r => by simp [jAlts, wAlts, jAlts_w r]
  | .litAlt (.imm _) _ :: _ => rfl
  | .litAlt .unit _ :: _ => rfl
  | .ctorAlt .. :: _ => rfl

mutual
theorem tCodeD_jCode {cl tp} :
    ∀ active c, tCodeD cl tp c = true → jCode cl tp active c = true
  | _, .ret _, _ => rfl
  | act, .letLit _ _ (.word _ _) k, h => by
    simp only [tCodeD, jCode, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, tCodeD_jCode act k h.2⟩
  | act, .letLit _ _ .unit k, h => by
    simp only [tCodeD, jCode, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, tCodeD_jCode act k h.2⟩
  | act, .letOp _ _ _ _ k, h => by
    simp only [tCodeD, jCode, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, tCodeD_jCode act k h.2⟩
  | act, .guard _ f r, h => by
    simp only [tCodeD, jCode, Bool.and_eq_true] at h ⊢
    exact ⟨⟨h.1.1, tCodeD_jCode act f h.1.2⟩, tCodeD_jCode act r h.2⟩
  | act, .cases _ alts none, h => by
    simp only [tCodeD, jCode, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, tAltsD_jAlts act alts h.2⟩
  | act, .cases _ alts (some c), h => by
    simp only [tCodeD, jCode, Bool.and_eq_true] at h ⊢
    exact ⟨⟨h.1.1, tAltsD_jAlts act alts h.1.2⟩, tCodeD_jCode act c h.2⟩
  | act, .call _ _ _ _ k, h => by
    simp only [tCodeD, jCode, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, tCodeD_jCode act k h.2⟩
  | _, .letLit _ _ (.imm _) _, h | _, .alloc .., h | _, .reuse .., h
  | _, .rcInc .., h | _, .rcDec .., h | _, .jp .., h | _, .jmp .., h
  | _, .unreachable, h => by simp [tCodeD] at h

theorem tAltsD_jAlts {cl tp} :
    ∀ active alts, tAltsD cl tp alts = true → jAlts cl tp active alts = true
  | _, [], _ => rfl
  | act, .litAlt (.word _ _) b :: r, h => by
    simp only [tAltsD, jAlts, Bool.and_eq_true] at h ⊢
    exact ⟨tCodeD_jCode act b h.1, tAltsD_jAlts act r h.2⟩
  | _, .litAlt (.imm _) _ :: _, h | _, .litAlt .unit _ :: _, h
  | _, .ctorAlt .. :: _, h => by simp [tAltsD] at h
end

mutual
theorem jCode_lf {cl tp} :
    ∀ active c, jCode cl tp active c = true → lfCode c = true
  | _, .ret _, _ => rfl
  | act, .letLit _ _ (.word _ _) k, h => by
    simp only [jCode, Bool.and_eq_true] at h
    simp [lfCode, jCode_lf act k h.2]
  | act, .letLit _ _ .unit k, h => by
    simp only [jCode, Bool.and_eq_true] at h
    simp [lfCode, jCode_lf act k h.2]
  | act, .letOp _ _ op _ k, h => by
    simp only [jCode, Bool.and_eq_true] at h
    simp [lfCode, opOK_lfOp h.1.1, jCode_lf act k h.2]
  | act, .guard g f r, h => by
    simp only [jCode, Bool.and_eq_true] at h
    simp [lfCode, gSimple_lfGuard h.1.1, jCode_lf act f h.1.2, jCode_lf act r h.2]
  | act, .cases _ alts none, h => by
    simp only [jCode, Bool.and_eq_true] at h
    simp [lfCode, lfOpt, h.1, jAlts_lf act alts h.2]
  | act, .cases _ alts (some c), h => by
    simp only [jCode, Bool.and_eq_true] at h
    simp [lfCode, lfOpt, h.1.1, jAlts_lf act alts h.1.2, jCode_lf act c h.2]
  | act, .call _ _ _ _ k, h => by
    simp only [jCode, Bool.and_eq_true] at h
    simp only [lfCode, Bool.and_eq_true]
    exact ⟨h.1.2, jCode_lf act k h.2⟩
  | act, .jp _ _ body k, h => by
    simp only [jCode, Bool.and_eq_true] at h
    simp only [lfCode, Bool.and_eq_true]
    exact ⟨jCode_lf _ body h.1.2, jCode_lf _ k h.2⟩
  | _, .jmp _ _, _ => rfl
  | _, .letLit _ _ (.imm _) _, h | _, .alloc .., h | _, .reuse .., h
  | _, .rcInc .., h | _, .rcDec .., h | _, .unreachable, h => by simp [jCode] at h

theorem jAlts_lf {cl tp} :
    ∀ active alts, jAlts cl tp active alts = true → lfAlts alts = true
  | _, [], _ => rfl
  | act, .litAlt (.word _ _) b :: r, h => by
    simp only [jAlts, Bool.and_eq_true] at h
    simp [lfAlts, lfAlt, jCode_lf act b h.1, jAlts_lf act r h.2]
  | _, .litAlt (.imm _) _ :: _, h | _, .litAlt .unit _ :: _, h
  | _, .ctorAlt .. :: _, h => by simp [jAlts] at h
end

mutual
theorem jCode_mono {cl cl' : String → Bool} {tp} (hc : ∀ f, cl f = true → cl' f = true) :
    ∀ active c, jCode cl tp active c = true → jCode cl' tp active c = true
  | _, .ret _, _ => rfl
  | act, .letLit _ _ (.word _ _) k, h => by
    simp only [jCode, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, jCode_mono hc act k h.2⟩
  | act, .letLit _ _ .unit k, h => by
    simp only [jCode, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, jCode_mono hc act k h.2⟩
  | act, .letOp _ _ _ _ k, h => by
    simp only [jCode, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, jCode_mono hc act k h.2⟩
  | act, .call _ _ f _ k, h => by
    simp only [jCode, Bool.and_eq_true] at h ⊢
    exact ⟨⟨⟨⟨hc f h.1.1.1.1, h.1.1.1.2⟩, h.1.1.2⟩, h.1.2⟩, jCode_mono hc act k h.2⟩
  | act, .guard _ f r, h => by
    simp only [jCode, Bool.and_eq_true] at h ⊢
    exact ⟨⟨h.1.1, jCode_mono hc act f h.1.2⟩, jCode_mono hc act r h.2⟩
  | act, .cases _ alts none, h => by
    simp only [jCode, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, jAlts_mono hc act alts h.2⟩
  | act, .cases _ alts (some c), h => by
    simp only [jCode, Bool.and_eq_true] at h ⊢
    exact ⟨⟨h.1.1, jAlts_mono hc act alts h.1.2⟩, jCode_mono hc act c h.2⟩
  | act, .jp _ _ body k, h => by
    simp only [jCode, Bool.and_eq_true] at h ⊢
    exact ⟨⟨h.1.1, jCode_mono hc _ body h.1.2⟩, jCode_mono hc _ k h.2⟩
  | _, .jmp _ _, h => h
  | _, .letLit _ _ (.imm _) _, h | _, .alloc .., h | _, .reuse .., h
  | _, .rcInc .., h | _, .rcDec .., h | _, .unreachable, h => by simp [jCode] at h

theorem jAlts_mono {cl cl' : String → Bool} {tp} (hc : ∀ f, cl f = true → cl' f = true) :
    ∀ active alts, jAlts cl tp active alts = true → jAlts cl' tp active alts = true
  | _, [], _ => rfl
  | act, .litAlt (.word _ _) b :: r, h => by
    simp only [jAlts, Bool.and_eq_true] at h ⊢
    exact ⟨jCode_mono hc act b h.1, jAlts_mono hc act r h.2⟩
  | _, .litAlt (.imm _) _ :: _, h | _, .litAlt .unit _ :: _, h
  | _, .ctorAlt .. :: _, h => by simp [jAlts] at h
end

mutual
/-- Static basic-block step bound for `jCode` execution under join-point fuel map `jf`. -/
def jFuel (jf : List (JoinPointId × Nat)) : Code → Nat
  | .ret _ => 1
  | .letLit _ _ _ k => jFuel jf k
  | .letOp _ _ _ _ k => jFuel jf k
  | .call _ _ _ _ k => jFuel jf k
  | .guard _ f r => 1 + Nat.max (jFuel jf f) (jFuel jf r)
  | .cases _ alts d =>
    let df := match d with | some c => jFuel jf c | none => 1
    jAltsFuel jf alts df
  | .jp id _ body k =>
    let shadowed := jf.filter (·.1 != id)
    let bf := jFuel shadowed body
    jFuel ((id, bf) :: shadowed) k
  | .jmp id _ =>
    match jf.find? (·.1 == id) with
    | some (_, bf) => 1 + bf
    | none => 1
  | _ => 1

def jAltsFuel (jf : List (JoinPointId × Nat)) : List (Alt Code) → Nat → Nat
  | [], df => df
  | .litAlt _ b :: r, df => 1 + Nat.max (jFuel jf b) (jAltsFuel jf r df)
  | .ctorAlt _ _ _ b :: r, df => 1 + Nat.max (jFuel jf b) (jAltsFuel jf r df)
end

/-- `lower_call_inv` extended with `activeJps` and `nextJpUid` preservation. -/
theorem lower_call_invJ {rt n lbl acc st dst ty f args k st'} (hu : (ty != .unit) = true)
    (hf : (!f.startsWith "lean_native_rt_") = true)
    (hl : lowerCodeCFG rt (n + 1) lbl [] acc st (.call dst ty f args k) = some st') :
    ∃ argPairs f' pTys rTy, ∃ st1 : LowerState, args.mapM (argPairOf st) = some argPairs ∧
      (st.localSigs.find? (·.1 == f) = some (f', pTys, rTy) ∨
       st.externSigs.find? (·.1 == f) = some (f', pTys, rTy)) ∧
      pTys.map llvmTypeOfLNIR = argPairs.map (·.1) ∧ llvmTypeOfLNIR rTy = llvmTypeOfLNIR ty ∧
      st1.nextTmp = st.nextTmp + 1 ∧ st1.blocks = st.blocks ∧ st1.allJps = st.allJps ∧
      st1.localSigs = st.localSigs ∧ st1.externSigs = st.externSigs ∧ st1.varTys = st.varTys ∧
      st1.varOps = st.varOps ∧ st1.nextBlk = st.nextBlk ∧
      st1.activeJps = st.activeJps ∧ st1.nextJpUid = st.nextJpUid ∧
      lowerCodeCFG rt n lbl [] (acc ++ [.call (some (varReg dst st.nextTmp)) (llvmTypeOfLNIR ty) f argPairs])
        (st1.bindVar dst ty (.reg (varReg dst st.nextTmp))) k = some st' := by
  simp only [lowerCodeCFG, bind, Option.bind] at hl
  split at hl
  · simp at hl
  rename_i argPairs hap
  simp at hu hf
  simp [hu, hf] at hl
  split at hl
  · rename_i f' pTys rTy hfind
    split at hl
    · rename_i hty
      exact ⟨argPairs, f', pTys, rTy, (st.freshVarReg dst).2, hap, Or.inl hfind, hty.1, hty.2,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hl⟩
    · simp at hl
  · split at hl
    · rename_i f' pTys rTy hfind
      split at hl
      · rename_i hty
        refine ⟨argPairs, f', pTys, rTy, (st.freshVarReg dst).2.needExtern f, hap, Or.inr hfind,
          hty.1, hty.2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hl⟩ <;>
          simp [LowerState.needExtern, LowerState.freshVarReg] <;> split <;> rfl
      · simp at hl
    · simp at hl

/-! ## 2. `JPInfo` table invariants across `lowerCodeCFG` -/

/-- Equality of the immutable registration fields of two `JPInfo` entries. -/
def JPCoreEq (a b : JPInfo) : Prop :=
  a.uid = b.uid ∧ a.origId = b.origId ∧ a.params = b.params ∧ a.body = b.body ∧
  a.capVars = b.capVars ∧ a.capOps = b.capOps ∧ a.capActiveJps = b.capActiveJps

theorem JPCoreEq.trans {a b c : JPInfo} (h1 : JPCoreEq a b) (h2 : JPCoreEq b c) : JPCoreEq a c :=
  ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.1.trans h2.2.2.1, h1.2.2.2.1.trans h2.2.2.2.1,
   h1.2.2.2.2.1.trans h2.2.2.2.2.1, h1.2.2.2.2.2.1.trans h2.2.2.2.2.2.1,
   h1.2.2.2.2.2.2.trans h2.2.2.2.2.2.2⟩

/-- Incoming edges recorded for `uid = u` in `jps` (`[]` if not yet registered). -/
def incomingOf (jps : List JPInfo) (u : Nat) : List (BlockLabel × List Operand) :=
  match jps.find? (·.uid == u) with
  | some info => info.incoming
  | none => []

/-- Well-formedness of `st.allJps` during lowering. -/
def JPTblOK (cl : String → Bool) (tp : LNIRType → Bool) (st : LowerState) : Prop :=
  st.allJps.map (·.uid) = List.range st.nextJpUid ∧
  ∀ info ∈ st.allJps,
    hasNoDupNat (info.params.map (·.id)) = true ∧
    (∀ p ∈ info.params, tp p.ty = true) ∧
    ∃ act, jCode cl tp act info.body = true

theorem find_uid_of_mem {jps : List JPInfo} {n : Nat}
    (hr : jps.map (·.uid) = List.range n) {info : JPInfo} (hm : info ∈ jps) :
    jps.find? (·.uid == info.uid) = some info ∧ info.uid < n := by
  have hnd : (jps.map (·.uid)).Nodup := hr ▸ List.nodup_range
  have hlt : info.uid < n := List.mem_range.1 (hr ▸ List.mem_map_of_mem hm)
  refine ⟨?_, hlt⟩
  clear hr hlt
  induction jps with
  | nil => simp at hm
  | cons x xs ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.1 hm with rfl | hxs
    · simp
    · have hne : x.uid ≠ info.uid := fun e => hnd.1 (e ▸ List.mem_map_of_mem hxs)
      have hb : (x.uid == info.uid) = false := Bool.eq_false_iff.2 (fun e => hne (eq_of_beq e))
      rw [List.find?_cons, hb]
      exact ih hxs hnd.2

theorem eq_of_mem_uid {jps : List JPInfo} {n : Nat}
    (hr : jps.map (·.uid) = List.range n) {a b : JPInfo}
    (ha : a ∈ jps) (hb : b ∈ jps) (hu : a.uid = b.uid) : a = b := by
  have fa := (find_uid_of_mem hr ha).1
  have fb := (find_uid_of_mem hr hb).1
  rw [hu] at fa
  rw [fa] at fb
  exact Option.some.inj fb

theorem find_uid_none_ge {jps : List JPInfo} {n u : Nat}
    (hr : jps.map (·.uid) = List.range n) (hu : n ≤ u) :
    jps.find? (·.uid == u) = none := by
  rw [List.find?_eq_none]
  intro x hx
  have hlt : x.uid < n := List.mem_range.1 (hr ▸ List.mem_map_of_mem hx)
  simp; omega

/-- Monotonic transition of `LowerState` and emitted blocks `X` across `lowerCodeCFG`. -/
def CFGStep (cl : String → Bool) (tp : LNIRType → Bool) (lbl : String) (st st' : LowerState) : Prop :=
  st.nextTmp ≤ st'.nextTmp ∧ st.nextBlk ≤ st'.nextBlk ∧ st.nextJpUid ≤ st'.nextJpUid ∧
  st'.localSigs = st.localSigs ∧ st'.externSigs = st.externSigs ∧
  JPTblOK cl tp st' ∧
  (∀ info ∈ st.allJps, ∃ info' ∈ st'.allJps,
    JPCoreEq info' info ∧ info'.elaborated = info.elaborated) ∧
  (∀ info' ∈ st'.allJps, st.nextJpUid ≤ info'.uid → info'.elaborated = false) ∧
  ∃ X, st'.blocks = st.blocks ++ X ∧
    (∀ b ∈ X, b.phis = []) ∧
    ((∀ n, lbl = blkLabel n → n < st.nextBlk) → LP X lbl st.nextBlk st'.nextBlk) ∧
    (∀ u, ∃ Δ, incomingOf st'.allJps u = incomingOf st.allJps u ++ Δ ∧
      List.Sublist (Δ.map Prod.fst) (X.map (·.label)))

theorem CFGStep.of_sameJps {cl tp lbl} {st st1 st' : LowerState}
    (h1 : st.nextTmp ≤ st1.nextTmp) (hb : st1.blocks = st.blocks) (hj : st1.allJps = st.allJps)
    (hnb : st1.nextBlk = st.nextBlk) (hnj : st1.nextJpUid = st.nextJpUid)
    (hl : st1.localSigs = st.localSigs) (hx : st1.externSigs = st.externSigs)
    (hs : CFGStep cl tp lbl st1 st') : CFGStep cl tp lbl st st' := by
  obtain ⟨t1, b1, j1, ls1, es1, htbl, hold, hnew, X, hX, hph, hLP, hinc⟩ := hs
  refine ⟨Nat.le_trans h1 t1, hnb ▸ b1, hnj ▸ j1, ls1.trans hl, es1.trans hx, htbl, ?_, ?_,
    X, hb ▸ hX, hph, hnb ▸ hLP, ?_⟩
  · intro info hi
    exact hold info (hj ▸ hi)
  · intro info' hi' hu
    exact hnew info' hi' (hnj ▸ hu)
  · intro u
    simpa [hj] using hinc u

private theorem find_uid_map_preserve {jps : List JPInfo} (f : JPInfo → JPInfo)
    (hf : ∀ j ∈ jps, (f j).uid = j.uid) (u : Nat) :
    (jps.map f).find? (·.uid == u) = (jps.find? (·.uid == u)).map f := by
  induction jps with
  | nil => rfl
  | cons j js ih =>
    have h1 := hf j (by simp)
    by_cases he : (j.uid == u) = true
    · have he' : ((f j).uid == u) = true := by rw [h1]; exact he
      simp [List.find?, he, he']
    · have he0 : (j.uid == u) = false := Bool.eq_false_iff.2 he
      have he' : ((f j).uid == u) = false := by rw [h1]; exact he0
      simp [List.find?, he0, he', ih (fun x hx => hf x (by simp [hx]))]

theorem registerJP_step {cl tp} {st st1 : LowerState} {id : JoinPointId} {ps : List Param} {body : Code}
    (htbl : JPTblOK cl tp st) (hps : ∀ p ∈ ps, tp p.ty = true)
    (hbody : ∃ act, jCode cl tp act body = true)
    (hr : st.registerJP id ps body = some st1) :
    JPTblOK cl tp st1 ∧ st1.nextTmp = st.nextTmp ∧ st1.blocks = st.blocks ∧
    st1.nextBlk = st.nextBlk ∧ st1.nextJpUid = st.nextJpUid + 1 ∧
    st1.localSigs = st.localSigs ∧ st1.externSigs = st.externSigs ∧
    (∀ info ∈ st.allJps, ∃ info' ∈ st1.allJps,
      JPCoreEq info' info ∧ info'.elaborated = info.elaborated) ∧
    (∀ info' ∈ st1.allJps, st.nextJpUid ≤ info'.uid → info'.elaborated = false) ∧
    (∀ u, incomingOf st1.allJps u = incomingOf st.allJps u) := by
  unfold LowerState.registerJP at hr
  split at hr
  · simp at hr
  · rename_i hnd
    simp only [Bool.not_eq_true', Bool.not_eq_false] at hnd
    simp only [Option.some.injEq] at hr
    subst hr
    refine ⟨⟨?_, ?_⟩, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
    · simp [List.map_append, htbl.1, List.range_succ]
    · intro info hi
      simp only [List.mem_append, List.mem_singleton] at hi
      rcases hi with hi | rfl
      · exact htbl.2 info hi
      · exact ⟨hnd, hps, hbody⟩
    · intro info hi
      exact ⟨info, List.mem_append_left _ hi, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
    · intro info' hi' hu
      simp only [List.mem_append, List.mem_singleton] at hi'
      rcases hi' with hi' | rfl
      · have hlt := (find_uid_of_mem htbl.1 hi').2
        omega
      · rfl
    · intro u
      unfold incomingOf
      by_cases hu : u < st.nextJpUid
      · obtain ⟨x, hx⟩ : ∃ x, st.allJps.find? (·.uid == u) = some x := by
          have hmem : u ∈ st.allJps.map (·.uid) := by rw [htbl.1]; exact List.mem_range.2 hu
          obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hmem
          exact ⟨y, (find_uid_of_mem htbl.1 hy).1⟩
        rw [List.find?_append, hx]; rfl
      · have hnone := find_uid_none_ge htbl.1 (Nat.not_lt.1 hu)
        rw [List.find?_append, hnone]
        simp only [Option.none_or, List.find?_singleton]
        by_cases he : (st.nextJpUid == u) = true <;> simp [he]

theorem recordJump_step {cl tp} {st st1 : LowerState} {id : JoinPointId} {lbl targetLbl : BlockLabel}
    {acc : List LLVMInstr} {args : List VarId} (htbl : JPTblOK cl tp st)
    (hr : st.recordJump id lbl args = some (targetLbl, st1)) :
    CFGStep cl tp lbl st (st1.addBlock { label := lbl, phis := [], body := acc, term := .br targetLbl }) := by
  unfold LowerState.recordJump at hr
  simp only [bind, Option.bind] at hr
  cases ha : st.activeJps.find? (·.1 == id) with
  | none => simp [ha] at hr
  | some pair =>
    obtain ⟨orig, targetUid⟩ := pair
    simp only [ha] at hr
    cases hf : st.allJps.find? (·.uid == targetUid) with
    | none => simp [hf] at hr
    | some info =>
      simp only [hf] at hr
      split at hr
      · simp at hr
      · split at hr
        · simp at hr
        · rename_i argOps hmap
          simp only [Option.some.injEq, Prod.mk.injEq] at hr
          obtain ⟨rfl, rfl⟩ := hr
          let upd := fun j : JPInfo =>
            if j.uid == targetUid then { j with incoming := j.incoming ++ [(lbl, argOps)] } else j
          have huid : ∀ j ∈ st.allJps, (upd j).uid = j.uid := by
            intro j _; dsimp only [upd]; split <;> rfl
          have htbl' : JPTblOK cl tp
              ({ st with allJps := st.allJps.map upd }.addBlock
                { label := lbl, phis := [], body := acc, term := .br (jpLabel targetUid) }) := by
            refine ⟨?_, ?_⟩
            · simp only [LowerState.addBlock]
              rw [List.map_map]
              have : (List.map ((fun x : JPInfo => x.uid) ∘ upd) st.allJps) = st.allJps.map (·.uid) :=
                List.map_congr_left huid
              exact this.trans htbl.1
            · intro info' hi'
              simp only [LowerState.addBlock, List.mem_map] at hi'
              obtain ⟨j, hj, rfl⟩ := hi'
              have hjok := htbl.2 j hj
              dsimp only [upd]
              split <;> exact hjok
          refine ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, rfl, rfl, htbl', ?_, ?_,
            [{ label := lbl, phis := [], body := acc, term := .br (jpLabel targetUid) }],
            rfl, by simp, fun _ => LP_one _ _ _, ?_⟩
          · intro j hj
            refine ⟨upd j, List.mem_map_of_mem hj, ?_, ?_⟩
            · dsimp only [upd]; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
            · dsimp only [upd]; split <;> rfl
          · intro info' hi' hu
            simp only [LowerState.addBlock, List.mem_map] at hi'
            obtain ⟨j, hj, rfl⟩ := hi'
            rw [huid j hj] at hu
            have hlt := (find_uid_of_mem htbl.1 hj).2
            omega
          · intro u
            simp only [LowerState.addBlock, incomingOf]
            rw [find_uid_map_preserve upd huid u]
            cases hfu : st.allJps.find? (·.uid == u) with
            | none =>
              exact ⟨[], by simp, List.nil_sublist _⟩
            | some ju =>
              dsimp only [Option.map, upd]
              split
              · exact ⟨[(lbl, argOps)], rfl, by simp⟩
              · exact ⟨[], by simp, List.nil_sublist _⟩

/-- Compose two consecutive `CFGStep`s across a two-way branch (`guard` or `cases` compare block). -/
theorem CFGStep.branch2 {cl tp lbl} {st st1 s4 s5 s6 st' : LowerState}
    (b0 : LLVMBlock) (hb0 : b0.label = lbl) (hph0 : b0.phis = [])
    (ht1 : st.nextTmp ≤ st1.nextTmp) (hb1 : st1.blocks = st.blocks)
    (hj1 : st1.allJps = st.allJps) (hnb1 : st1.nextBlk = st.nextBlk)
    (hnj1 : st1.nextJpUid = st.nextJpUid) (hl1 : st1.localSigs = st.localSigs)
    (hx1 : st1.externSigs = st.externSigs)
    (hb4 : s4.blocks = st1.blocks ++ [b0]) (hj4 : s4.allJps = st1.allJps)
    (hnb4 : s4.nextBlk = st1.nextBlk + 2) (hnj4 : s4.nextJpUid = st1.nextJpUid)
    (ht4 : st1.nextTmp ≤ s4.nextTmp) (hl4 : s4.localSigs = st1.localSigs)
    (hx4 : s4.externSigs = st1.externSigs)
    (hs5 : CFGStep cl tp (blkLabel st1.nextBlk) s4 s5)
    (hb6 : s6.blocks = s5.blocks) (hj6 : s6.allJps = s5.allJps)
    (hnb6 : s6.nextBlk = s5.nextBlk) (hnj6 : s6.nextJpUid = s5.nextJpUid)
    (ht6 : s5.nextTmp ≤ s6.nextTmp) (hl6 : s6.localSigs = s5.localSigs)
    (hx6 : s6.externSigs = s5.externSigs)
    (hs6 : CFGStep cl tp (blkLabel (st1.nextBlk + 1)) s6 st') :
    CFGStep cl tp lbl st st' := by
  obtain ⟨t5, nb5, nj5, ls5, es5, htbl5, hold5, hnew5, X1, hX1, hph1, hLP1, hinc1⟩ := hs5
  obtain ⟨t6, nb6, nj6, ls6, es6, htbl6, hold6, hnew6, X2, hX2, hph2, hLP2, hinc2⟩ := hs6
  refine ⟨by omega, by omega, by omega,
    ls6.trans (hl6.trans (ls5.trans (hl4.trans hl1))),
    es6.trans (hx6.trans (es5.trans (hx4.trans hx1))),
    htbl6, ?_, ?_, b0 :: (X1 ++ X2), ?_, ?_, ?_, ?_⟩
  · intro info hi
    obtain ⟨i5, hi5, hc5, he5⟩ := hold5 info (hj4 ▸ hj1 ▸ hi)
    obtain ⟨i6, hi6, hc6, he6⟩ := hold6 i5 (hj6 ▸ hi5)
    exact ⟨i6, hi6, hc6.trans hc5, he6.trans he5⟩
  · intro info' hi' hu
    by_cases hmid : s5.nextJpUid ≤ info'.uid
    · exact hnew6 info' hi' (hnj6 ▸ hmid)
    · have hlt : info'.uid < s5.nextJpUid := Nat.not_le.1 hmid
      have hmem5 : info'.uid ∈ s5.allJps.map (·.uid) := by
        rw [htbl5.1]; exact List.mem_range.2 hlt
      obtain ⟨i5, hi5, huid5⟩ := List.mem_map.1 hmem5
      obtain ⟨i6, hi6, hc6, he6⟩ := hold6 i5 (hj6 ▸ hi5)
      have heq : i6 = info' := eq_of_mem_uid htbl6.1 hi6 hi' (hc6.1.trans huid5)
      subst heq
      rw [he6]
      exact hnew5 i5 hi5 (by omega)
  · rw [hX2, hb6, hX1, hb4, hb1]
    simp [List.append_assoc]
  · intro b hb
    simp only [List.mem_cons, List.mem_append] at hb
    rcases hb with rfl | hb | hb
    · exact hph0
    · exact hph1 b hb
    · exact hph2 b hb
  · intro H
    have p1 : LP X1 (blkLabel st.nextBlk) (st.nextBlk + 2) s5.nextBlk := by
      have := hLP1 (fun n hn => by have := blkLabel_inj hn; omega)
      simpa [hnb4, hnb1] using this
    have p2 : LP X2 (blkLabel (st.nextBlk + 1)) s5.nextBlk st'.nextBlk := by
      have := hLP2 (fun n hn => by have := blkLabel_inj hn; omega)
      simpa [hnb6, hnb1] using this
    exact LP_combine b0 hb0 H p1 p2 (by omega) (hnb6 ▸ nb6)
  · intro u
    obtain ⟨Δ1, e1, s1⟩ := hinc1 u
    obtain ⟨Δ2, e2, s2⟩ := hinc2 u
    rw [hj6] at e2
    rw [hj4, hj1] at e1
    refine ⟨Δ1 ++ Δ2, by rw [e2, e1, List.append_assoc], ?_⟩
    rw [List.map_cons, List.map_append, List.map_append]
    exact List.Sublist.cons _ (List.Sublist.append s1 s2)

theorem altsJ_cfg_inv (cl : String → Bool) (tp : LNIRType → Bool) (rt : LLVMType)
    (active : List (JoinPointId × List LNIRType))
    (dflt : Option Code) (hd : dflt.all (jCode cl tp active) = true)
    (sop : Operand) (sv so sj) (s : ScalarTy) (w : IntWidth) (N : Nat)
    (HS : ∀ rf < N, ∀ act lbl acc st c st',
      JPTblOK cl tp st → jCode cl tp act c = true →
      lowerCodeCFG rt rf lbl [] acc st c = some st' → CFGStep cl tp lbl st st') :
    ∀ alts rem lbl ins cur st', rem ≤ N → JPTblOK cl tp cur → wAlts (jCode cl tp active) alts = true →
      lowerCodeCFG.emitScalarAlts rt dflt sop sv so sj s w rem lbl [] ins cur alts = some st' →
      CFGStep cl tp lbl cur st' := by
  intro alts
  induction alts with
  | nil =>
    intro rem lbl ins cur st' hr htbl _ hl
    rcases rem with _ | rf
    · simp [lowerCodeCFG.emitScalarAlts] at hl
    · cases dflt with
      | none =>
        simp [lowerCodeCFG.emitScalarAlts, LowerState.addBlock] at hl
        subst hl
        refine ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, rfl, rfl, htbl,
          fun info hi => ⟨info, hi, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩,
          fun info' hi' hu => absurd (find_uid_of_mem htbl.1 hi').2 (Nat.not_lt.2 hu),
          [_], rfl, by simp, fun _ => LP_one _ _ _,
          fun _ => ⟨[], by simp, List.nil_sublist _⟩⟩
      | some dc =>
        simp only [lowerCodeCFG.emitScalarAlts] at hl
        have hs := HS rf (by omega) active lbl ins
          { cur with varTys := sv, varOps := so, activeJps := sj } dc st' htbl (by simpa using hd) hl
        exact CFGStep.of_sameJps (Nat.le_refl _) rfl rfl rfl rfl rfl rfl hs
  | cons alt more ih =>
    intro rem lbl ins cur st' hr htbl ht hl
    rcases rem with _ | rf
    · simp [lowerCodeCFG.emitScalarAlts] at hl
    · cases alt with
      | ctorAlt => simp [wAlts] at ht
      | litAlt l b =>
        cases l with
        | imm => simp [wAlts] at ht
        | unit => simp [wAlts] at ht
        | word s' bv =>
          simp only [wAlts, Bool.and_eq_true] at ht
          by_cases hs : s' = s
          · subst hs
            simp [lowerCodeCFG.emitScalarAlts] at hl
            obtain ⟨s5, h5, h6⟩ := Option.bind_eq_some_iff.1 hl
            have hs5 := HS rf (by omega) active _ [] _ b s5 ⟨by exact htbl.1, by exact htbl.2⟩ ht.1 h5
            have hs6 := ih rf _ [] s5 st' (by omega) hs5.2.2.2.2.2.1 ht.2 h6
            let b0 : LLVMBlock :=
              { label := lbl, phis := [],
                body := ins ++ [.icmp cur.freshTmp.1 .eq (.int w) sop (constWordOp s' bv)],
                term := .condBr (.reg cur.freshTmp.1) cur.freshTmp.2.freshBlk.1
                  cur.freshTmp.2.freshBlk.2.freshBlk.1 }
            exact CFGStep.branch2
              (st1 := cur.freshTmp.2)
              (s4 := { (cur.freshTmp.2.freshBlk.2.freshBlk.2.addBlock b0) with
                varTys := sv, varOps := so, activeJps := sj })
              (s5 := s5) (s6 := s5) b0
              rfl rfl (Nat.le_succ _) rfl rfl rfl rfl rfl rfl
              rfl rfl rfl rfl (Nat.le_refl _) rfl rfl
              hs5 rfl rfl rfl rfl (Nat.le_refl _) rfl rfl hs6
          · simp [lowerCodeCFG.emitScalarAlts, hs] at hl

theorem jCode_cfg_inv (cl : String → Bool) (tp : LNIRType → Bool) (rt : LLVMType) :
    ∀ fuel active lbl acc st c st', JPTblOK cl tp st → jCode cl tp active c = true →
      lowerCodeCFG rt fuel lbl [] acc st c = some st' → CFGStep cl tp lbl st st' := by
  intro fuel
  induction fuel using Nat.strongRecOn with
  | ind fuel IH =>
    rcases fuel with _ | n
    · intro active lbl acc st c st' _ _ hl; simp [lowerCodeCFG] at hl
    have ih := IH n (Nat.lt_succ_self n)
    intro active lbl acc st c st' htbl hc hl
    cases c
    case ret x =>
      cases hxv : st.lookupVar? x with
      | none => simp [lowerCodeCFG, hxv] at hl
      | some p =>
        obtain ⟨ty, op⟩ := p
        simp [lowerCodeCFG, hxv, LowerState.addBlock] at hl
        obtain ⟨-, rfl⟩ := hl
        refine ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, rfl, rfl, htbl,
          fun info hi => ⟨info, hi, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩,
          fun info' hi' hu => absurd (find_uid_of_mem htbl.1 hi').2 (Nat.not_lt.2 hu),
          [_], rfl, by simp, fun _ => LP_one _ _ _,
          fun _ => ⟨[], by simp, List.nil_sublist _⟩⟩
    case letLit dst ty lit k =>
      cases lit with
      | word s bv =>
        by_cases hty : ty = .scalar s
        · subst hty
          simp [lowerCodeCFG] at hl
          simp only [jCode, Bool.and_eq_true] at hc
          exact CFGStep.of_sameJps (Nat.le_refl _) rfl rfl rfl rfl rfl rfl
            (ih active lbl acc (st.bindVar _ _ _) k st' htbl hc.2 hl)
        · simp [lowerCodeCFG, hty] at hl
      | unit =>
        by_cases hty : ty = .unit
        · subst hty
          simp [lowerCodeCFG] at hl
          simp only [jCode, Bool.and_eq_true] at hc
          exact CFGStep.of_sameJps (Nat.le_refl _) rfl rfl rfl rfl rfl rfl
            (ih active lbl acc (st.bindVar _ _ _) k st' htbl hc.2 hl)
        · simp [lowerCodeCFG, hty] at hl
      | imm _ => simp [jCode] at hc
    case letOp dst ty op args k =>
      simp only [jCode, Bool.and_eq_true] at hc
      obtain ⟨⟨hop, -⟩, hk⟩ := hc
      cases hp : lowerPrimOp st dst ty op args with
      | none => simp [lowerCodeCFG, hp] at hl
      | some p =>
        obtain ⟨ins, st1⟩ := p
        simp [lowerCodeCFG, hp] at hl
        obtain ⟨s1, s2, s3, s4, s5, -, s7, s8, -⟩ := op_stepJ hop hp
        have htbl1 : JPTblOK cl tp st1 := ⟨by rw [s3, s8]; exact htbl.1, by rw [s3]; exact htbl.2⟩
        exact CFGStep.of_sameJps s1 s2 s3 s7 s8 s4 s5 (ih active lbl _ st1 k st' htbl1 hk hl)
    case call dst ty f args k =>
      simp only [jCode, Bool.and_eq_true] at hc
      obtain ⟨⟨⟨⟨-, -⟩, hu⟩, hf⟩, hk⟩ := hc
      obtain ⟨_, _, _, _, st1, _, _, _, _, h1, h2, h3, h4, h5, _, _, hnb, _, hnj, hl2⟩ :=
        lower_call_invJ hu hf hl
      let st2 := st1.bindVar dst ty (.reg (varReg dst st.nextTmp))
      have htbl2 : JPTblOK cl tp st2 := ⟨by show st1.allJps.map _ = List.range st1.nextJpUid; rw [h3, hnj]; exact htbl.1,
        by show ∀ info ∈ st1.allJps, _; rw [h3]; exact htbl.2⟩
      exact CFGStep.of_sameJps (show st.nextTmp ≤ st2.nextTmp by show st.nextTmp ≤ st1.nextTmp; omega)
        h2 h3 hnb hnj h4 h5 (ih active lbl _ st2 k st' htbl2 hk hl2)
    case guard g f r =>
      simp only [jCode, Bool.and_eq_true] at hc
      obtain ⟨⟨hg, hf⟩, hr⟩ := hc
      obtain ⟨cop, cins, st1, st5, hgc, h5, h6⟩ := lower_guard_inv hl
      obtain ⟨hs1, hn1⟩ := guard_struct hg hgc
      have hb1 : st1.blocks = st.blocks := (congrArg LowerState.blocks hs1 :)
      have hj1 : st1.allJps = st.allJps := (congrArg LowerState.allJps hs1 :)
      have hnb1 : st1.nextBlk = st.nextBlk := (congrArg LowerState.nextBlk hs1 :)
      have hnj1 : st1.nextJpUid = st.nextJpUid := (congrArg LowerState.nextJpUid hs1 :)
      have hl1 : st1.localSigs = st.localSigs := (congrArg LowerState.localSigs hs1 :)
      have hx1 : st1.externSigs = st.externSigs := (congrArg LowerState.externSigs hs1 :)
      have htbl4 : JPTblOK cl tp (gSt4 st1 lbl acc cins cop) :=
        ⟨by show st1.allJps.map _ = List.range st1.nextJpUid; rw [hj1, hnj1]; exact htbl.1,
         by show ∀ info ∈ st1.allJps, _; rw [hj1]; exact htbl.2⟩
      have hs5 := ih active _ [] _ f st5 htbl4 hf h5
      have hs6 := ih active _ [] _ r st'
        ⟨by exact hs5.2.2.2.2.2.1.1, by exact hs5.2.2.2.2.2.1.2⟩ hr h6
      exact CFGStep.branch2
        (st1 := st1) (s4 := gSt4 st1 lbl acc cins cop) (s5 := st5) (s6 := _)
        (gBlk st1 lbl acc cins cop) rfl rfl
        hn1 hb1 hj1 hnb1 hnj1 hl1 hx1
        rfl rfl rfl rfl (Nat.le_refl _) rfl rfl
        hs5 rfl rfl rfl rfl (Nat.le_refl _) rfl rfl hs6
    case cases scrut alts d =>
      obtain ⟨hc', hd⟩ :
          ((!alts.isEmpty) = true ∧ wAlts (jCode cl tp active) alts = true) ∧
          d.all (jCode cl tp active) = true := by
        cases d <;> simp_all [jCode, jAlts_w]
      cases hsv : st.lookupVar? scrut with
      | none => simp [lowerCodeCFG, hsv] at hl
      | some p =>
        obtain ⟨sty, sop⟩ := p
        cases sty with
        | scalar s =>
          simp [lowerCodeCFG, hsv] at hl
          exact altsJ_cfg_inv cl tp rt active d hd sop _ _ _ s _ n
            (fun rf hrf => IH rf (by omega)) alts n lbl acc st st' (Nat.le_refl _) htbl hc'.2 hl
        | unit => simp [lowerCodeCFG, hsv] at hl
        | obj =>
          rcases alts with _ | ⟨a, more⟩
          · simp at hc'
          rcases n with _ | m <;> rcases a with _ | ⟨l, _⟩ <;> (try cases l) <;>
            first
              | (simp [wAlts] at hc'; done)
              | (simp [lowerCodeCFG, hsv, lowerCodeCFG.emitObjAlts] at hl; done)
    case jp id ps body k =>
      simp only [jCode, Bool.and_eq_true, List.all_eq_true] at hc
      obtain ⟨⟨⟨-, hps⟩, hbody⟩, hk⟩ := hc
      simp only [lowerCodeCFG, bind, Option.bind] at hl
      cases hr : st.registerJP id ps body with
      | none => simp [hr] at hl
      | some st1 =>
        simp only [hr] at hl
        obtain ⟨htbl1, hnt1, hb1, hnb1, hnj1, hls1, hes1, hold1, hnew1, hinc1⟩ :=
          registerJP_step htbl hps ⟨_, hbody⟩ hr
        obtain ⟨t2, nb2, nj2, ls2, es2, htbl2, hold2, hnew2, X, hX, hph, hLP, hinc2⟩ :=
          ih _ lbl acc st1 k st' htbl1 hk hl
        refine ⟨hnt1 ▸ t2, hnb1 ▸ nb2, by omega, ls2.trans hls1, es2.trans hes1, htbl2,
          ?_, ?_, X, hb1 ▸ hX, hph, hnb1 ▸ hLP, ?_⟩
        · intro info hi
          obtain ⟨i1, hi1, hc1, he1⟩ := hold1 info hi
          obtain ⟨i2, hi2, hc2, he2⟩ := hold2 i1 hi1
          exact ⟨i2, hi2, hc2.trans hc1, he2.trans he1⟩
        · intro info' hi' hu
          by_cases hmid : st1.nextJpUid ≤ info'.uid
          · exact hnew2 info' hi' hmid
          · have hlt : info'.uid < st1.nextJpUid := Nat.not_le.1 hmid
            have hmem1 : info'.uid ∈ st1.allJps.map (·.uid) := by
              rw [htbl1.1]; exact List.mem_range.2 hlt
            obtain ⟨i1, hi1, huid1⟩ := List.mem_map.1 hmem1
            obtain ⟨i2, hi2, hc2, he2⟩ := hold2 i1 hi1
            have heq : i2 = info' := eq_of_mem_uid htbl2.1 hi2 hi' (hc2.1.trans huid1)
            subst heq
            rw [he2]
            exact hnew1 i1 hi1 (by omega)
        · intro u
          obtain ⟨Δ, e, s⟩ := hinc2 u
          rw [hinc1 u] at e
          exact ⟨Δ, e, s⟩
    case jmp id args =>
      simp only [lowerCodeCFG, bind, Option.bind] at hl
      cases hr : st.recordJump id lbl args with
      | none => simp [hr] at hl
      | some pair =>
        obtain ⟨targetLbl, st1⟩ := pair
        simp only [hr, Option.some.injEq] at hl
        subst hl
        exact recordJump_step htbl hr
    all_goals simp [jCode] at hc

/-! ## 3. `drainDeferredJPs` invariants: unique block labels, unique predecessors, elaboration -/

/-- State invariant preserved from `"entry"` lowering through every `drainDeferredJPs` iteration. -/
def JPStateWF (cl : String → Bool) (tp : LNIRType → Bool) (st : LowerState) : Prop :=
  JPTblOK cl tp st ∧
  (∀ b ∈ st.blocks, b.phis = []) ∧
  (st.blocks.map (·.label)).Nodup ∧
  (∀ b ∈ st.blocks, b.label = "entry" ∨
    (∃ n, n < st.nextBlk ∧ b.label = blkLabel n) ∨
    (∃ info ∈ st.allJps, info.elaborated = true ∧ b.label = jpLabel info.uid)) ∧
  (∀ u, List.Sublist ((incomingOf st.allJps u).map Prod.fst) (st.blocks.map (·.label)))

/-- Exact `stBody` state built by `drainDeferredJPs` when elaborating `info`. -/
def jpBodySt (st : LowerState) (info : JPInfo) : LowerState :=
  let marked := st.allJps.map fun j =>
    if j.uid == info.uid then { j with elaborated := true } else j
  info.params.foldl (fun (s : LowerState) (p : Param) =>
      s.bindVar p.id p.ty (.reg (jpPhiReg info.uid p.id)))
    { st with
      allJps := marked
      varTys := info.capVars
      varOps := info.capOps
      activeJps := info.capActiveJps }

theorem jpParamsFold_pres (uid : Nat) :
    ∀ (ps : List Param) (s : LowerState),
      let s' := ps.foldl (fun (a : LowerState) (p : Param) =>
        a.bindVar p.id p.ty (.reg (jpPhiReg uid p.id))) s
      s'.allJps = s.allJps ∧ s'.blocks = s.blocks ∧ s'.nextTmp = s.nextTmp ∧
      s'.nextBlk = s.nextBlk ∧ s'.nextJpUid = s.nextJpUid ∧
      s'.localSigs = s.localSigs ∧ s'.externSigs = s.externSigs
  | [], _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | p :: ps, s => jpParamsFold_pres uid ps (s.bindVar p.id p.ty (.reg (jpPhiReg uid p.id)))

theorem drain_step_wf {cl tp rt codeFuel} {st stAfter : LowerState} {info : JPInfo}
    (hwf : JPStateWF cl tp st)
    (hfind : st.allJps.find? (fun i => !i.incoming.isEmpty && !i.elaborated) = some info)
    (hl : lowerCodeCFG rt codeFuel (jpLabel info.uid) [] [] (jpBodySt st info) info.body = some stAfter) :
    JPStateWF cl tp stAfter ∧
    st.nextTmp ≤ stAfter.nextTmp ∧ st.nextBlk ≤ stAfter.nextBlk ∧ st.nextJpUid ≤ stAfter.nextJpUid ∧
    stAfter.localSigs = st.localSigs ∧ stAfter.externSigs = st.externSigs ∧
    (∀ j ∈ st.allJps, ∃ j' ∈ stAfter.allJps, JPCoreEq j' j ∧
      j'.elaborated = (if j.uid == info.uid then true else j.elaborated)) ∧
    (∀ j' ∈ stAfter.allJps, st.nextJpUid ≤ j'.uid → j'.elaborated = false) := by
  obtain ⟨htbl, hph, hnd, hkind, hsub⟩ := hwf
  have himem : info ∈ st.allJps := List.mem_of_find?_eq_some hfind
  have hielab : info.elaborated = false := by
    have hp := List.find?_some hfind
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
    exact hp.2
  obtain ⟨_, _, act, hbody⟩ := htbl.2 info himem
  let mark := fun j : JPInfo => if j.uid == info.uid then { j with elaborated := true } else j
  have hmuid : ∀ j ∈ st.allJps, (mark j).uid = j.uid := by
    intro j _; dsimp only [mark]; split <;> rfl
  have fp := jpParamsFold_pres info.uid info.params
    { st with allJps := st.allJps.map mark, varTys := info.capVars, varOps := info.capOps,
              activeJps := info.capActiveJps }
  have htblB : JPTblOK cl tp (jpBodySt st info) := by
    refine ⟨?_, ?_⟩
    · show (jpBodySt st info).allJps.map (·.uid) = List.range (jpBodySt st info).nextJpUid
      have e1 : (jpBodySt st info).allJps = st.allJps.map mark := fp.1
      have e2 : (jpBodySt st info).nextJpUid = st.nextJpUid := fp.2.2.2.2.1
      rw [e1, e2, List.map_map]
      have : List.map ((fun x : JPInfo => x.uid) ∘ mark) st.allJps = st.allJps.map (·.uid) :=
        List.map_congr_left hmuid
      exact this.trans htbl.1
    · intro j' hj'
      rw [show (jpBodySt st info).allJps = st.allJps.map mark from fp.1] at hj'
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hj'
      have hjok := htbl.2 j hj
      dsimp only [mark]; split <;> exact hjok
  have hs := jCode_cfg_inv cl tp rt codeFuel act (jpLabel info.uid) [] (jpBodySt st info) info.body
    stAfter htblB hbody hl
  obtain ⟨t1, nb1, nj1, ls1, es1, htblA, holdA, hnewA, X, hX, hphX, hLPA, hincA⟩ := hs
  have hbt : (jpBodySt st info).nextTmp = st.nextTmp := fp.2.2.1
  have hbnb : (jpBodySt st info).nextBlk = st.nextBlk := fp.2.2.2.1
  have hbnj : (jpBodySt st info).nextJpUid = st.nextJpUid := fp.2.2.2.2.1
  have hbls : (jpBodySt st info).localSigs = st.localSigs := fp.2.2.2.2.2.1
  have hbes : (jpBodySt st info).externSigs = st.externSigs := fp.2.2.2.2.2.2
  have hbb : (jpBodySt st info).blocks = st.blocks := fp.2.1
  have hbj : (jpBodySt st info).allJps = st.allJps.map mark := fp.1
  rw [hbt] at t1
  rw [hbnb] at nb1 hLPA
  rw [hbnj] at nj1 hnewA
  rw [hbls] at ls1
  rw [hbes] at es1
  rw [hbb] at hX
  have hLP : LP X (jpLabel info.uid) st.nextBlk stAfter.nextBlk :=
    hLPA (fun n hn => absurd hn.symm (blkLabel_ne_jpLabel n info.uid))
  have holdM : ∀ j ∈ st.allJps, ∃ j' ∈ stAfter.allJps, JPCoreEq j' j ∧
      j'.elaborated = (if j.uid == info.uid then true else j.elaborated) := by
    intro j hj
    have hmj : mark j ∈ (jpBodySt st info).allJps := by
      rw [hbj]; exact List.mem_map_of_mem hj
    obtain ⟨j', hj', hc', he'⟩ := holdA (mark j) hmj
    refine ⟨j', hj', hc'.trans ?_, he'.trans ?_⟩
    · dsimp only [mark]; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · dsimp only [mark]; split <;> simp
  refine ⟨⟨htblA, ?_, ?_, ?_, ?_⟩, t1, nb1, nj1, ls1, es1, holdM, hnewA⟩
  · intro b hb
    rw [hX] at hb
    rcases List.mem_append.1 hb with hb | hb
    · exact hph b hb
    · exact hphX b hb
  · rw [hX, List.map_append, List.nodup_append]
    refine ⟨hnd, hLP.1, ?_⟩
    intro a ha c hc hac
    obtain ⟨b1, hb1, rfl⟩ := List.mem_map.1 ha
    obtain ⟨b2, hb2, rfl⟩ := List.mem_map.1 hc
    rcases hLP.2 b2 hb2 with hjp2 | ⟨n2, hn2, hlo2, -⟩
    · rcases hkind b1 hb1 with hent1 | ⟨n1, -, hblk1⟩ | ⟨i1, hi1, hel1, hjp1⟩
      · exact entry_ne_jpLabel info.uid (hent1.symm.trans (hac.trans hjp2))
      · exact blkLabel_ne_jpLabel n1 info.uid (hblk1.symm.trans (hac.trans hjp2))
      · have huid : i1.uid = info.uid := jpLabel_inj (hjp1.symm.trans (hac.trans hjp2))
        have heq := eq_of_mem_uid htbl.1 hi1 himem huid
        subst heq
        rw [hielab] at hel1
        cases hel1
    · rcases hkind b1 hb1 with hent1 | ⟨n1, hlt1, hblk1⟩ | ⟨i1, -, -, hjp1⟩
      · exact entry_ne n2 (hent1.symm.trans (hac.trans hn2))
      · have := blkLabel_inj (hblk1.symm.trans (hac.trans hn2))
        omega
      · exact blkLabel_ne_jpLabel n2 i1.uid (hn2.symm.trans (hac.symm.trans hjp1))
  · intro b hb
    rw [hX] at hb
    rcases List.mem_append.1 hb with hb | hb
    · rcases hkind b hb with hent | ⟨n, hlt, hblk⟩ | ⟨i1, hi1, hel1, hjp1⟩
      · exact Or.inl hent
      · exact Or.inr (Or.inl ⟨n, by omega, hblk⟩)
      · obtain ⟨j1, hj1, hc1, he1⟩ := holdM i1 hi1
        refine Or.inr (Or.inr ⟨j1, hj1, ?_, hc1.1.symm ▸ hjp1⟩)
        rw [he1, hel1]; split <;> rfl
    · rcases hLP.2 b hb with hjp | ⟨n, hn, _, hhi⟩
      · obtain ⟨j0, hj0, hc0, he0⟩ := holdM info himem
        simp only [beq_self_eq_true, ite_true] at he0
        exact Or.inr (Or.inr ⟨j0, hj0, he0, hc0.1.symm ▸ hjp⟩)
      · exact Or.inr (Or.inl ⟨n, hhi, hn⟩)
  · intro u
    obtain ⟨Δ, e, s⟩ := hincA u
    have hincM : incomingOf (jpBodySt st info).allJps u = incomingOf st.allJps u := by
      rw [hbj]
      unfold incomingOf
      rw [find_uid_map_preserve mark hmuid u]
      cases st.allJps.find? (·.uid == u) with
      | none => rfl
      | some j => simp only [Option.map_some]; dsimp only [mark]; split <;> rfl
    rw [hincM] at e
    rw [e, hX, List.map_append, List.map_append]
    exact List.Sublist.append (hsub u) s

theorem drain_inv {cl tp rt codeFuel} :
    ∀ budget {st st2 : LowerState},
      JPStateWF cl tp st →
      drainDeferredJPs rt budget codeFuel st = some st2 →
      JPStateWF cl tp st2 ∧
      st.nextTmp ≤ st2.nextTmp ∧ st.nextBlk ≤ st2.nextBlk ∧ st.nextJpUid ≤ st2.nextJpUid ∧
      st2.localSigs = st.localSigs ∧ st2.externSigs = st.externSigs ∧
      (∀ j ∈ st.allJps, ∃ j2 ∈ st2.allJps, JPCoreEq j2 j ∧
        (j.elaborated = true → j2.elaborated = true)) ∧
      (∀ j2 ∈ st2.allJps, j2.incoming.isEmpty = false → j2.elaborated = true)
  | 0, _, _, _, hd => by simp [drainDeferredJPs] at hd
  | budget + 1, st, st2, hwf, hd => by
    unfold drainDeferredJPs at hd
    cases hfind : st.allJps.find? (fun i => !i.incoming.isEmpty && !i.elaborated) with
    | none =>
      simp only [hfind, Option.some.injEq] at hd
      subst hd
      refine ⟨hwf, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, rfl, rfl,
        fun j hj => ⟨j, hj, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, id⟩, ?_⟩
      intro j2 hj2 hne
      have hnone := List.find?_eq_none.1 hfind j2 hj2
      cases hj2e : j2.elaborated
      · simp [hj2e] at hnone
        rw [hnone] at hne
        cases hne
      · rfl
    | some info =>
      simp only [hfind, List.forIn_pure_yield_eq_foldl] at hd
      simp only [pure, bind, Option.bind] at hd
      have hbodyEq :
          List.foldl (fun (b : LowerState) (a : Param) =>
            b.bindVar a.id a.ty (.reg (jpPhiReg info.uid a.id)))
            { st with
              allJps := List.map (fun j => if j.uid == info.uid then { j with elaborated := true } else j) st.allJps
              varTys := info.capVars, varOps := info.capOps, activeJps := info.capActiveJps }
            info.params = jpBodySt st info := rfl
      rw [hbodyEq] at hd
      cases hl : lowerCodeCFG rt codeFuel (jpLabel info.uid) [] [] (jpBodySt st info) info.body with
      | none => rw [hl] at hd; cases hd
      | some stAfter =>
        rw [hl] at hd
        dsimp only at hd
        obtain ⟨hwfA, tA, nbA, njA, lsA, esA, holdA, _⟩ := drain_step_wf hwf hfind hl
        obtain ⟨hwf2, t2, nb2, nj2, ls2, es2, hold2, hall2⟩ := drain_inv budget hwfA hd
        refine ⟨hwf2, Nat.le_trans tA t2, Nat.le_trans nbA nb2, Nat.le_trans njA nj2,
          ls2.trans lsA, es2.trans esA, ?_, hall2⟩
        intro j hj
        obtain ⟨jA, hjA, hcA, heA⟩ := holdA j hj
        obtain ⟨j2, hj2, hc2, he2⟩ := hold2 jA hjA
        refine ⟨j2, hj2, hc2.trans hcA, fun hje => he2 ?_⟩
        rw [heA, hje]; split <;> rfl

/-- Any unelaborated `info ∈ st.allJps` that ends up with non-empty `incoming` in `st2` was
    elaborated at an exact intermediate step `stD` of `drainDeferredJPs`. -/
theorem drain_elaborates_of_false {cl tp rt codeFuel} :
    ∀ budget {st st2 : LowerState} {info : JPInfo},
      JPStateWF cl tp st →
      drainDeferredJPs rt budget codeFuel st = some st2 →
      info ∈ st.allJps → info.elaborated = false →
      (incomingOf st2.allJps info.uid).isEmpty = false →
      ∃ remBudget stD infoD stAfter,
        JPStateWF cl tp stD ∧
        st.nextTmp ≤ stD.nextTmp ∧ st.nextJpUid ≤ stD.nextJpUid ∧
        stD.localSigs = st.localSigs ∧ stD.externSigs = st.externSigs ∧
        JPCoreEq infoD info ∧
        lowerCodeCFG rt codeFuel (jpLabel info.uid) [] [] (jpBodySt stD infoD) info.body = some stAfter ∧
        JPStateWF cl tp stAfter ∧
        drainDeferredJPs rt remBudget codeFuel stAfter = some st2
  | 0, _, _, _, _, hd, _, _, _ => by simp [drainDeferredJPs] at hd
  | budget + 1, st, st2, info, hwf, hd, himem, hifalse, hne2 => by
    unfold drainDeferredJPs at hd
    cases hfind : st.allJps.find? (fun i => !i.incoming.isEmpty && !i.elaborated) with
    | none =>
      simp only [hfind, Option.some.injEq] at hd
      subst hd
      have hfu := (find_uid_of_mem hwf.1.1 himem).1
      simp only [incomingOf, hfu] at hne2
      have hnone := List.find?_eq_none.1 hfind info himem
      simp [hifalse] at hnone
      rw [hnone] at hne2
      cases hne2
    | some picked =>
      simp only [hfind, List.forIn_pure_yield_eq_foldl] at hd
      simp only [pure, bind, Option.bind] at hd
      have hbodyEq :
          List.foldl (fun (b : LowerState) (a : Param) =>
            b.bindVar a.id a.ty (.reg (jpPhiReg picked.uid a.id)))
            { st with
              allJps := List.map (fun j => if j.uid == picked.uid then { j with elaborated := true } else j) st.allJps
              varTys := picked.capVars, varOps := picked.capOps, activeJps := picked.capActiveJps }
            picked.params = jpBodySt st picked := rfl
      rw [hbodyEq] at hd
      cases hl : lowerCodeCFG rt codeFuel (jpLabel picked.uid) [] [] (jpBodySt st picked) picked.body with
      | none => rw [hl] at hd; cases hd
      | some stAfter =>
        rw [hl] at hd
        dsimp only at hd
        obtain ⟨hwfA, tA, _, njA, lsA, esA, holdA, _⟩ := drain_step_wf hwf hfind hl
        by_cases heqU : picked.uid = info.uid
        · have hpmem := List.mem_of_find?_eq_some hfind
          have hpeq : picked = info := eq_of_mem_uid hwf.1.1 hpmem himem heqU
          subst hpeq
          exact ⟨budget, st, picked, stAfter, hwf, Nat.le_refl _, Nat.le_refl _, rfl, rfl,
            ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hl, hwfA, hd⟩
        · obtain ⟨infoA, hiA, hcA, heA⟩ := holdA info himem
          have hneB : (info.uid == picked.uid) = false :=
            Bool.eq_false_iff.2 (fun e => heqU (eq_of_beq e).symm)
          simp only [hneB, Bool.false_eq_true, ite_false, hifalse] at heA
          rw [← hcA.1] at hne2
          obtain ⟨remB, stD, infoD, stAfterD, hwfD, tD, njD, lsD, esD, hcD, hlD, hwfAD, hdD⟩ :=
            drain_elaborates_of_false budget hwfA hd hiA heA hne2
          refine ⟨remB, stD, infoD, stAfterD, hwfD, Nat.le_trans tA tD, Nat.le_trans njA njD,
            lsD.trans lsA, esD.trans esA, hcD.trans hcA, ?_, hwfAD, hdD⟩
          simpa [hcA.1, hcA.2.2.2.1] using hlD

/-! ## 4. `attachJPPhis` invariants, `LabelsNodup`, and `phi` resolution -/

/-- Exact `PhiNode` list built by `attachJPPhis` for an elaborated `JPInfo`. -/
def jpPhisOf (info : JPInfo) : List PhiNode :=
  info.params.zipIdx.map fun (p, idx) =>
    let inc := info.incoming.map fun (predLbl, ops) =>
      (ops[idx]?.getD (.constInt .i8 0), predLbl)
    { dst := jpPhiReg info.uid p.id, ty := llvmTypeOfLNIR p.ty, incomings := inc }

private theorem attach_mapM_inv {jps : List JPInfo} :
    ∀ (bs out : List LLVMBlock),
      (bs.mapM fun blk =>
        match jps.find? (fun info => jpLabel info.uid == blk.label) with
        | none => some blk
        | some info =>
          if info.incoming.isEmpty then none
          else some { blk with phis := jpPhisOf info }) = some out →
      out.map (·.label) = bs.map (·.label) ∧
      (∀ b ∈ bs, (∀ u, b.label ≠ jpLabel u) → b ∈ out) ∧
      (∀ b ∈ bs, ∀ info, jps.find? (fun i => jpLabel i.uid == b.label) = some info →
        { b with phis := jpPhisOf info } ∈ out)
  | [], out, h => by
    simp at h; subst h; exact ⟨rfl, by simp, by simp⟩
  | b :: bs, out, h => by
    rw [List.mapM_cons] at h
    cases hf : jps.find? (fun info => jpLabel info.uid == b.label) with
    | none =>
      simp only [hf, bind, Option.bind] at h
      split at h
      · simp at h
      · rename_i rest hm
        simp only [pure, Option.some.injEq] at h
        subst h
        obtain ⟨h1, h2, h3⟩ := attach_mapM_inv bs rest hm
        refine ⟨by simp [h1], ?_, ?_⟩
        · intro x hx hno
          rcases List.mem_cons.1 hx with rfl | hx
          · exact List.mem_cons_self ..
          · exact List.mem_cons_of_mem _ (h2 x hx hno)
        · intro x hx info hfi
          rcases List.mem_cons.1 hx with rfl | hx
          · rw [hf] at hfi; cases hfi
          · exact List.mem_cons_of_mem _ (h3 x hx info hfi)
    | some info =>
      by_cases hinc : info.incoming.isEmpty = true
      · simp only [hf, hinc, ite_true, bind, Option.bind] at h
        cases h
      · have hincF : info.incoming.isEmpty = false := Bool.eq_false_iff.2 hinc
        simp only [hf, hincF, Bool.false_eq_true, ite_false, bind, Option.bind] at h
        split at h
        · simp at h
        · rename_i rest hm
          simp only [pure, Option.some.injEq] at h
          subst h
          obtain ⟨h1, h2, h3⟩ := attach_mapM_inv bs rest hm
          refine ⟨by simp [h1], ?_, ?_⟩
          · intro x hx hno
            rcases List.mem_cons.1 hx with rfl | hx
            · have hbeq : (jpLabel info.uid == x.label) = true :=
                List.find?_some (p := fun i : JPInfo => jpLabel i.uid == x.label) hf
              have hlbl : jpLabel info.uid = x.label := eq_of_beq hbeq
              exact absurd hlbl.symm (hno info.uid)
            · exact List.mem_cons_of_mem _ (h2 x hx hno)
          · intro x hx info' hfi
            rcases List.mem_cons.1 hx with rfl | hx
            · rw [hf] at hfi
              cases hfi
              exact List.mem_cons_self ..
            · exact List.mem_cons_of_mem _ (h3 x hx info' hfi)

theorem find_jpLabel_of_uid {jps : List JPInfo} {n : Nat}
    (hr : jps.map (·.uid) = List.range n) {info : JPInfo} (hm : info ∈ jps) :
    jps.find? (fun i => jpLabel i.uid == jpLabel info.uid) = some info := by
  have hnd : (jps.map (·.uid)).Nodup := hr ▸ List.nodup_range
  clear hr
  induction jps with
  | nil => simp at hm
  | cons x xs ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.1 hm with rfl | hxs
    · simp
    · have hne : jpLabel x.uid ≠ jpLabel info.uid :=
        fun e => hnd.1 (jpLabel_inj e ▸ List.mem_map_of_mem hxs)
      have hb : (jpLabel x.uid == jpLabel info.uid) = false :=
        Bool.eq_false_iff.2 (fun e => hne (eq_of_beq e))
      rw [List.find?_cons, hb]
      exact ih hxs hnd.2

theorem attachJPPhis_inv {cl tp} {st2 : LowerState} {bs : List LLVMBlock}
    (hwf : JPStateWF cl tp st2) (ha : attachJPPhis st2 = some bs) :
    bs.map (·.label) = st2.blocks.map (·.label) ∧
    (bs.map (·.label)).Nodup ∧
    (∀ b ∈ st2.blocks, (∀ u, b.label ≠ jpLabel u) → b ∈ bs) ∧
    (∀ b ∈ st2.blocks, ∀ info ∈ st2.allJps, b.label = jpLabel info.uid →
      { b with phis := jpPhisOf info } ∈ bs ∧ (info.incoming.map Prod.fst).Nodup) := by
  have h12 := attach_mapM_inv (jps := st2.allJps) st2.blocks bs ha
  refine ⟨h12.1, h12.1 ▸ hwf.2.2.1, h12.2.1, ?_⟩
  intro b hb info him hlbl
  have hf : st2.allJps.find? (fun i => jpLabel i.uid == b.label) = some info := by
    rw [hlbl]; exact find_jpLabel_of_uid hwf.1.1 him
  have hfu := (find_uid_of_mem hwf.1.1 him).1
  have hsub := hwf.2.2.2.2 info.uid
  simp only [incomingOf, hfu] at hsub
  exact ⟨h12.2.2 b hb info hf, hwf.2.2.1.sublist hsub⟩

theorem entry_wf_of_cfg {cl tp} {st0 st1 : LowerState}
    (hb0 : st0.blocks = []) (hj0 : st0.allJps = [])
    (hnb0 : st0.nextBlk = 0) (hnj0 : st0.nextJpUid = 0)
    (hs : CFGStep cl tp "entry" st0 st1) :
    JPStateWF cl tp st1 ∧ ∀ info ∈ st1.allJps, info.elaborated = false := by
  obtain ⟨_, _, _, _, _, htbl1, _, hnew1, X, hX, hph, hLP0, hinc1⟩ := hs
  rw [hb0, List.nil_append] at hX
  subst hX
  have hLP : LP st1.blocks "entry" 0 st1.nextBlk :=
    hnb0 ▸ hLP0 (fun n hn => absurd hn (entry_ne n))
  refine ⟨⟨htbl1, hph, hLP.1, ?_, ?_⟩, fun info hi => hnew1 info hi (by rw [hnj0]; exact Nat.zero_le _)⟩
  · intro b hb
    rcases hLP.2 b hb with hent | ⟨n, hn, _, hhi⟩
    · exact Or.inl hent
    · exact Or.inr (Or.inl ⟨n, hhi, hn⟩)
  · intro u
    obtain ⟨Δ, e, s⟩ := hinc1 u
    have h0 : incomingOf st0.allJps u = [] := by simp [incomingOf, hj0]
    rw [h0, List.nil_append] at e
    rw [e]
    exact s

theorem paramFold_presJ : ∀ (ps : List Param) (b : LowerState × List LLVMParam),
    (ps.foldl paramStep b).1.blocks = b.1.blocks ∧
    (ps.foldl paramStep b).1.allJps = b.1.allJps ∧
    (ps.foldl paramStep b).1.nextBlk = b.1.nextBlk ∧
    (ps.foldl paramStep b).1.nextJpUid = b.1.nextJpUid ∧
    (ps.foldl paramStep b).1.activeJps = b.1.activeJps
  | [], _ => ⟨rfl, rfl, rfl, rfl, rfl⟩
  | p :: ps, b => paramFold_presJ ps (paramStep b p)

/-- **`LabelsNodup` discharged for every declaration in `jCode`.** -/
theorem jCode_decl_labels {cl tp localSigs ext fuel d fn exts}
    (hjc : jCode cl tp [] d.body = true)
    (hl : lowerDeclToFn localSigs d fuel ext = some (fn, exts)) : LabelsNodup fn := by
  simp only [lowerDeclToFn, List.forIn_pure_yield_eq_foldl] at hl
  split at hl
  · simp at hl
  · have hfold : List.foldl (fun (b : LowerState × List LLVMParam) (a : Param) =>
        ((b.fst.freshVarReg a.id).snd.bindVar a.id a.ty (Operand.reg (b.fst.freshVarReg a.id).fst),
          b.snd ++ [({ name := (b.fst.freshVarReg a.id).fst, ty := llvmTypeOfLNIR a.ty } : LLVMParam)]))
        (({ localSigs := localSigs, externSigs := ext } : LowerState), ([] : List LLVMParam)) d.params =
        d.params.foldl paramStep ({ localSigs := localSigs, externSigs := ext }, []) := rfl
    rw [hfold] at hl
    simp only [pure, bind, Option.bind] at hl
    cases fuel with
    | zero =>
      have hz : lowerCodeCFG (llvmTypeOfLNIR d.retTy) 0 "entry" [] []
          (d.params.foldl paramStep ({ localSigs := localSigs, externSigs := ext }, [])).1 d.body = none := rfl
      rw [hz] at hl
      cases hl
    | succ f =>
      cases hst1 : lowerCodeCFG (llvmTypeOfLNIR d.retTy) (f + 1) "entry" [] []
          (d.params.foldl paramStep ({ localSigs := localSigs, externSigs := ext }, [])).1 d.body with
      | none => rw [hst1] at hl; cases hl
      | some st1 =>
        rw [hst1] at hl
        dsimp only at hl
        cases hd : drainDeferredJPs (llvmTypeOfLNIR d.retTy) (f + 1) (f + 1) st1 with
        | none => rw [hd] at hl; cases hl
        | some st2 =>
          rw [hd] at hl
          dsimp only at hl
          cases ha : attachJPPhis st2 with
          | none => rw [ha] at hl; cases hl
          | some finalBlocks =>
            rw [ha] at hl
            simp only [Option.some.injEq, Prod.mk.injEq] at hl
            obtain ⟨rfl, rfl⟩ := hl
            obtain ⟨hb0, hj0, hnb0, hnj0, _⟩ :=
              paramFold_presJ d.params ({ localSigs := localSigs, externSigs := ext }, [])
            have htbl0 : JPTblOK cl tp
                (d.params.foldl paramStep ({ localSigs := localSigs, externSigs := ext }, [])).1 :=
              ⟨by rw [hj0, hnj0]; rfl, fun _ h => by rw [hj0] at h; simp at h⟩
            have hs1 := jCode_cfg_inv cl tp _ (f + 1) [] "entry" [] _ d.body st1 htbl0 hjc hst1
            obtain ⟨hwf1, _⟩ := entry_wf_of_cfg hb0 hj0 hnb0 hnj0 hs1
            obtain ⟨hwf2, _⟩ := drain_inv (f + 1) hwf1 hd
            exact (attachJPPhis_inv hwf2 ha).2.1

/-! ## 5. `evalPhis` + `commitPhis` environment establishment at join-point entry -/

theorem find_incoming_nodup {inc : List (BlockLabel × List Operand)}
    (hnd : (inc.map Prod.fst).Nodup) {predLbl : BlockLabel} {argOps : List Operand}
    (hm : (predLbl, argOps) ∈ inc) (g : List Operand → Operand) :
    (inc.map fun (pl, ops) => (g ops, pl)).find? (fun pair => pair.2 == predLbl) =
      some (g argOps, predLbl) := by
  induction inc with
  | nil => simp at hm
  | cons x xs ih =>
    obtain ⟨pl, ops⟩ := x
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.1 hm with h0 | hxs
    · cases h0
      simp
    · have hne : pl ≠ predLbl := fun e => hnd.1 (e ▸ List.mem_map.2 ⟨(predLbl, argOps), hxs, rfl⟩)
      have hb : (pl == predLbl) = false := Bool.eq_false_iff.2 (fun e => hne (eq_of_beq e))
      simp only [List.map_cons, List.find?_cons, hb]
      exact ih hnd.2 hxs

private theorem zipIdx_resolve_eq (uid : Nat) (inc : List (BlockLabel × List Operand))
    (hnd : (inc.map Prod.fst).Nodup) (predLbl : BlockLabel)
    (σ_jmp : ExecState) (nt_jmp nj_jmp : Nat) :
    ∀ (pfx ops : List Operand) (ps : List Param),
      ps.length = ops.length →
      (predLbl, pfx ++ ops) ∈ inc →
      (∀ op ∈ ops, OpOldJ nt_jmp nj_jmp op) →
      (ps.zipIdx pfx.length).map (fun (p, idx) =>
        let incs := inc.map fun (pl, os) => (os[idx]?.getD (.constInt .i8 0), pl)
        (jpPhiReg uid p.id,
         resolvePhi { σ_jmp with prevBlock := some predLbl } (llvmTypeOfLNIR p.ty)
           (some predLbl) incs)) =
      (ps.zip ops).map fun (p, op) => (jpPhiReg uid p.id, evalOperand σ_jmp op)
  | _, [], [], _, _, _ => rfl
  | _, [], _ :: _, hlen, _, _ => by simp at hlen
  | _, _ :: _, [], hlen, _, _ => by simp at hlen
  | pfx, op :: ops, p :: ps, hlen, hm, hops => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    have hidx : (pfx ++ op :: ops)[pfx.length]? = some op := by
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
    have hfind := find_incoming_nodup hnd hm (fun os => os[pfx.length]?.getD (.constInt .i8 0))
    have hopOld := hops op (by simp)
    have hres :
        resolvePhi { σ_jmp with prevBlock := some predLbl } (llvmTypeOfLNIR p.ty) (some predLbl)
          (inc.map fun (pl, os) => (os[pfx.length]?.getD (.constInt .i8 0), pl)) =
        evalOperand σ_jmp op := by
      unfold resolvePhi
      dsimp only
      rw [hfind, hidx]
      dsimp only [Option.getD]
      rw [evalTypedOperand_of_opOldJ _ _ hopOld, evalOperand_prevJ _ _ hopOld]
    have hm' : (predLbl, (pfx ++ [op]) ++ ops) ∈ inc := by simpa [List.append_assoc] using hm
    have hlen' : (pfx ++ [op]).length = pfx.length + 1 := by simp
    have ih := zipIdx_resolve_eq uid inc hnd predLbl σ_jmp nt_jmp nj_jmp (pfx ++ [op]) ops ps
      hlen hm' (fun o ho => hops o (by simp [ho]))
    rw [hlen'] at ih
    simp only [List.zipIdx_cons, List.zip_cons_cons, List.map_cons, hres, ih]

theorem evalPhis_jpPhisOf {info : JPInfo} {predLbl : BlockLabel} {argOps : List Operand}
    {nt_jmp nj_jmp : Nat} (σ_jmp : ExecState)
    (hnd : (info.incoming.map Prod.fst).Nodup)
    (hm : (predLbl, argOps) ∈ info.incoming)
    (hlen : info.params.length = argOps.length)
    (hops : ∀ op ∈ argOps, OpOldJ nt_jmp nj_jmp op) :
    evalPhis { σ_jmp with prevBlock := some predLbl } (some predLbl) (jpPhisOf info) =
      (info.params.zip argOps).map fun (p, op) => (jpPhiReg info.uid p.id, evalOperand σ_jmp op) := by
  unfold evalPhis jpPhisOf
  rw [List.map_map]
  exact zipIdx_resolve_eq info.uid info.incoming hnd predLbl σ_jmp nt_jmp nj_jmp [] argOps
    info.params hlen (by simpa using hm) hops

/-- Two states agree on all registers in `RegBelowJ nt nj`. -/
def AgreeBelow (nt nj : Nat) (σ1 σ2 : ExecState) : Prop :=
  ∀ r, RegBelowJ nt nj r → lookupReg σ2 r = lookupReg σ1 r

theorem evalOperand_agreeBelow {nt nj op} {σ1 σ2 : ExecState}
    (hop : OpOldJ nt nj op) (hag : AgreeBelow nt nj σ1 σ2) :
    evalOperand σ2 op = evalOperand σ1 op := by
  rcases hop with ⟨r, rfl, hr⟩ | ⟨w, b, rfl⟩
  · simp [evalOperand, hag r hr]
  · rfl

private theorem jpParamBindLoop {uid nt_cap : Nat} {σ_jmp : ExecState}
    {used : List Nat} :
    ∀ (ps : List Param) (vals : List Val) (ops : List Operand)
      (st : LowerState) (env env' : VarEnv) (σ : ExecState),
      hasNoDupNat (ps.map (·.id)) = true →
      (∀ u ∈ used, u ∉ ps.map (·.id)) →
      ps.length = ops.length →
      TysLL (ps.map (·.ty)) vals (ops.map (evalOperand σ_jmp)) →
      bindParamList ps vals env = some env' →
      (∀ x ty op, st.lookupVar? x = some (ty, op) →
        ∃ v, env.lookup? x = some v ∧ ValLL ty v (evalOperand σ op) ∧ ValNorm v ∧
          (OpOldJ nt_cap uid op ∨ ∃ pid ∈ used, op = .reg (jpPhiReg uid pid))) →
      nt_cap ≤ st.nextTmp → uid < st.nextJpUid →
      EnvLLJ
        (ps.foldl (fun (s : LowerState) (p : Param) =>
          s.bindVar p.id p.ty (.reg (jpPhiReg uid p.id))) st)
        env'
        (commitPhis σ ((ps.zip ops).map fun (p, op) => (jpPhiReg uid p.id, evalOperand σ_jmp op)))
  | [], vals, ops, st, env, env', σ, _, _, hlen, htl, hb, hinv, hnt, hnj => by
    cases ops <;> simp at hlen
    cases vals <;> simp [TysLL] at htl
    simp [bindParamList] at hb
    subst hb
    intro x ty op hx
    obtain ⟨v, e1, e2, e3, e4⟩ := hinv x ty op hx
    refine ⟨v, e1, e2, e3, ?_⟩
    rcases e4 with hold | ⟨pid, -, rfl⟩
    · exact hold.mono hnt (Nat.le_of_lt hnj)
    · exact Or.inl ⟨_, rfl, Or.inr ⟨uid, pid, hnj, rfl⟩⟩
  | p :: ps, vals, ops, st, env, env', σ, hnd, hdisj, hlen, htl, hb, hinv, hnt, hnj => by
    cases ops with
    | nil => simp at hlen
    | cons op ops =>
      cases vals with
      | nil => simp [TysLL] at htl
      | cons v vals =>
        simp only [List.map_cons, hasNoDupNat, Bool.and_eq_true, Bool.not_eq_true'] at hnd
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
        obtain ⟨hvl, hvn, htl'⟩ := htl
        simp only [bindParamList] at hb
        simp only [List.foldl_cons, List.zip_cons_cons, List.map_cons, commitPhis]
        refine jpParamBindLoop (used := p.id :: used) ps vals ops
          (st.bindVar p.id p.ty (.reg (jpPhiReg uid p.id)))
          (env.bind p.id v) env'
          (bindReg σ (jpPhiReg uid p.id) (evalOperand σ_jmp op))
          hnd.2 ?_ hlen htl' hb ?_ hnt hnj
        · intro u hu
          rcases List.mem_cons.1 hu with rfl | hu
          · intro hm
            have hc := List.contains_iff_mem.2 hm
            rw [hnd.1] at hc
            cases hc
          · exact fun hm => hdisj u hu (List.mem_cons_of_mem _ hm)
        · intro x ty op' hx
          rw [lookupVar_bindVar] at hx
          by_cases hxp : x = p.id
          · simp only [hxp, ite_true, Option.some.injEq, Prod.mk.injEq] at hx
            obtain ⟨rfl, rfl⟩ := hx
            refine ⟨v, by simp [lookup_bind, hxp], ?_, hvn, Or.inr ⟨p.id, by simp, rfl⟩⟩
            simpa [evalOperand, lookupReg, bindReg, List.lookup] using hvl
          · simp only [hxp, ite_false] at hx
            obtain ⟨v0, e1, e2, e3, e4⟩ := hinv x ty op' hx
            refine ⟨v0, by simp [lookup_bind, hxp, e1], ?_, e3, ?_⟩
            · rcases e4 with hold | ⟨pid, hpid, rfl⟩
              · rw [evalOperand_bindReg_oldJ σ hold (fun r hr => jpPhiReg_freshJ hr p.id)]
                exact e2
              · have hnePid : pid ≠ p.id := fun e => hdisj pid hpid (by simp [e])
                have hneReg : jpPhiReg uid pid ≠ jpPhiReg uid p.id :=
                  fun e => hnePid (jpPhiReg_inj e).2
                have hbReg : (jpPhiReg uid pid == jpPhiReg uid p.id) = false :=
                  Bool.eq_false_iff.2 (fun e => hneReg (eq_of_beq e))
                simpa [evalOperand, lookupReg, bindReg, List.lookup, hbReg] using e2
            · rcases e4 with hold | ⟨pid, hpid, rfl⟩
              · exact Or.inl hold
              · exact Or.inr ⟨pid, List.mem_cons_of_mem _ hpid, rfl⟩

theorem jpParamsFold_varTy {tp : LNIRType → Bool} (uid : Nat) :
    ∀ (ps : List Param) (s : LowerState),
      VarTy s tp → (∀ p ∈ ps, tp p.ty = true) →
      VarTy (ps.foldl (fun (a : LowerState) (p : Param) =>
        a.bindVar p.id p.ty (.reg (jpPhiReg uid p.id))) s) tp
  | [], _, hs, _ => hs
  | p :: ps, s, hs, hps =>
    jpParamsFold_varTy uid ps _ (hs.bind (hps p (by simp))) (fun q hq => hps q (by simp [hq]))

/-- Committing `jpPhisOf info2` from predecessor `predLbl` establishes `EnvLLJ` and `VarTy` for
    `jpBodySt stD infoD` when `JPCoreEq infoD info2` holds. -/
theorem commitJPPhis_env {tp : LNIRType → Bool}
    {stCap stD : LowerState} {infoD info2 : JPInfo}
    {capEnv env' : VarEnv} {argVals : List Val} {argOps : List Operand}
    {predLbl : BlockLabel} {σ_cap σ_jmp : ExecState} {nt_jmp nj_jmp : Nat}
    (hcore : JPCoreEq infoD info2)
    (hndInc : (info2.incoming.map Prod.fst).Nodup)
    (hmInc : (predLbl, argOps) ∈ info2.incoming)
    (hndPs : hasNoDupNat (info2.params.map (·.id)) = true)
    (hpsTy : ∀ p ∈ info2.params, tp p.ty = true)
    (hlen : info2.params.length = argOps.length)
    (hops : ∀ op ∈ argOps, OpOldJ nt_jmp nj_jmp op)
    (htl : TysLL (info2.params.map (·.ty)) argVals (argOps.map (evalOperand σ_jmp)))
    (hb : bindParamList info2.params argVals capEnv = some env')
    (hEcap : EnvLLJ stCap capEnv σ_cap)
    (hVcap : VarTy stCap tp)
    (hag : AgreeBelow stCap.nextTmp info2.uid σ_cap σ_jmp)
    (hcapUid : stCap.nextJpUid = info2.uid)
    (hcapV : stCap.varTys = info2.capVars)
    (hcapO : stCap.varOps = info2.capOps)
    (hnt : stCap.nextTmp ≤ stD.nextTmp)
    (hnj : info2.uid < stD.nextJpUid) :
    let σ_in := { σ_jmp with prevBlock := some predLbl }
    let σ_jp := commitPhis σ_in (evalPhis σ_in σ_in.prevBlock (jpPhisOf info2))
    EnvLLJ (jpBodySt stD infoD) env' σ_jp ∧ VarTy (jpBodySt stD infoD) tp := by
  dsimp only
  rw [evalPhis_jpPhisOf σ_jmp hndInc hmInc hlen hops]
  unfold jpBodySt
  rw [hcore.1, hcore.2.2.1, hcore.2.2.2.2.1, hcore.2.2.2.2.2.1, hcore.2.2.2.2.2.2]
  refine ⟨?_, ?_⟩
  · refine jpParamBindLoop (uid := info2.uid) (nt_cap := stCap.nextTmp) (used := [])
      info2.params argVals argOps _ capEnv env' { σ_jmp with prevBlock := some predLbl }
      hndPs (by simp) hlen htl hb ?_ hnt hnj
    intro x ty op hx
    have hxCap : stCap.lookupVar? x = some (ty, op) := by
      simpa [LowerState.lookupVar?, hcapV, hcapO] using hx
    obtain ⟨v, e1, e2, e3, e4⟩ := hEcap x ty op hxCap
    rw [hcapUid] at e4
    refine ⟨v, e1, ?_, e3, Or.inl e4⟩
    rw [evalOperand_prevJ _ _ e4, evalOperand_agreeBelow e4 hag]
    exact e2
  · refine jpParamsFold_varTy info2.uid info2.params _ ?_ hpsTy
    exact hVcap.congr hcapV.symm hcapO.symm

end LeanNative.Proofs.Lowering.LowerSim
