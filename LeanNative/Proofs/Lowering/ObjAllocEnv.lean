import LeanNative.Proofs.Lowering.ObjRcEnv

/-!
# Track B (object lowering 18/n): `alloc` against `HeapMemS` and `EnvLLO`

`alloc_env_step` lifts `ctorInit_instrs_sim` (#205) to the code level. It starts from the source
rule's premises (`objs.mapM env.lookup? = some objVals`, `scs.mapM (scPair env) = some scPairs`
(definitionally the `OmniEval.alloc` premise) and `heapAlloc h tag objVals scPairs = some (v, h')`)
and from the lowering's `emitCtorInitSeq` on a fresh register. It re-establishes `EnvLLO φ'` with
`dst ↦ v`, `HeapMemS φ' h'`, `PtrsBelow h'` and `EnvPtrs (env.bind dst v) h'.nextAddr`. Here `φ'`
agrees with `φ` below `h.nextAddr`; `EnvLLO.agree` moves the old bindings to `φ'`.

Helpers: `emitCtorInitSeq_st` (lowering only records externs; `SameVars`), `scPair_spec`,
`scPairs_zip` (the resolved pairs are `zipWith (·.2, ·) scs bvs`) and `ctorSetScalarShim_prefix`.
The two size premises (`hroom`, `hsz`) are the allocator's resource bounds, kept explicit.
-/

namespace LeanNative.Proofs.Lowering.ObjRel

open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Semantics LeanNative.Backend.TargetIR
open LeanNative.Backend.LLVMAst LeanNative.Backend.LLVMLower LeanNative.Proofs.Lowering.LowerSim
open LeanNative.Backend.RuntimeAbi

/-- `a` and `b` agree on every lowering-state field the object steps track. -/
def SameVars (a b : LowerState) : Prop :=
  a.varTys = b.varTys ∧ a.varOps = b.varOps ∧ a.nextTmp = b.nextTmp ∧ a.blocks = b.blocks ∧
    a.allJps = b.allJps ∧ a.localSigs = b.localSigs ∧ a.externSigs = b.externSigs

theorem sameVars_trans {a b c : LowerState} (h1 : SameVars a b) (h2 : SameVars b c) : SameVars a c := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := h1
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := h2
  exact ⟨a1.trans b1, a2.trans b2, a3.trans b3, a4.trans b4, a5.trans b5, a6.trans b6, a7.trans b7⟩

theorem sameVars_needExtern (a : LowerState) (s : String) : SameVars (a.needExtern s) a := by
  unfold LowerState.needExtern
  split
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem foldl_same {α γ : Type} (F : LowerState × γ → α → LowerState × γ) (hF : ∀ s x, SameVars (F s x).1 s.1) :
    ∀ (l : List α) (b : LowerState × γ), SameVars (l.foldl F b).1 b.1
  | [], _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | x :: l, b => sameVars_trans (foldl_same F hF l (F b x)) (hF b x)

/-- `emitCtorInitSeq` only records externs. -/
theorem emitCtorInitSeq_st {st : LowerState} {d : RegName} {tag : Nat} {objs : List VarId}
    {scs : List (VarId × ScalarTy)} {ins : List LLVMInstr} {st' : LowerState}
    (h : emitCtorInitSeq st none d tag objs scs = some (ins, st')) : SameVars st' st := by
  by_cases ht : tag ≥ 245
  · simp [emitCtorInitSeq, ht] at h
  by_cases hlen : objs.length ≥ 256
  · simp [emitCtorInitSeq, ht, hlen] at h
  simp only [emitCtorInitSeq, ht, hlen, ite_false, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨objOps, -, scR, -, ⟨ai, st1⟩, hai, r1, hr1, r2, hr2, h⟩ := h
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨-, rfl⟩ := h
  have e1 := forIn_opt_yield (fun x s => (s.1.needExtern "lean_native_rt_ctor_set", s.2 ++ [csetInstr d x])) _
    (fun x s r hb => by
      simp only [emitRtCall] at hb
      split at hb
      · simp only [Option.bind_some, pure, Option.some.injEq] at hb; exact hb.symm
      · cases hb) _ _ _ hr1
  have e2 := forIn_opt_yield (fun x (s : LowerState × List LLVMInstr × Nat) => (s.1.needExtern x.2.2.1,
        s.2.1 ++ [.call none .void x.2.2.1 [(.ptr 0, .reg d), (.int .i32, .constInt .i32 (BitVec.ofNat 32 s.2.2)),
          (.int x.2.2.2, x.1)]], s.2.2 + x.2.1.byteSize)) _
    (fun x s r hb => by
      simp only [emitRtCall] at hb
      split at hb
      · simp only [Option.bind_some, pure, Option.some.injEq] at hb; exact hb.symm
      · cases hb) _ _ _ hr2
  have h1 : SameVars st1 st := by
    simp only [emitRtCall] at hai
    split at hai
    · simp only [Option.some.injEq, Prod.mk.injEq] at hai; rw [← hai.2]; exact sameVars_needExtern _ _
    · cases hai
  rw [e2]
  refine sameVars_trans (foldl_same _ (fun s x => sameVars_needExtern _ _) _ _) ?_
  rw [e1]
  exact sameVars_trans (foldl_same _ (fun s x => sameVars_needExtern _ _) _ _) h1

/-- The source's scalar-field resolution (the `OmniEval.alloc` premise). -/
def scPair (env : VarEnv) : VarId × ScalarTy → Option (ScalarTy × BitVec 64) := fun (x, s) => do
  match ← env.lookup? x with
  | .word s' bv => if s == s' then some (s, s.clamp bv) else none
  | _ => none

theorem scalarTy_beq {s s' : ScalarTy} (h : (s == s') = true) : s = s' := by
  cases s <;> cases s' <;> first | rfl | (exact absurd h (by decide))

theorem scPair_spec {env : VarEnv} {x : VarId} {s : ScalarTy} {y : ScalarTy × BitVec 64}
    (h : scPair env (x, s) = some y) : ∃ bv, env.lookup? x = some (.word s bv) ∧ y = (s, s.clamp bv) := by
  simp only [scPair, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨w, hw, h⟩ := h
  cases w with
  | word s' bv =>
    simp only at h
    split at h
    · rename_i hb
      have := scalarTy_beq hb
      subst this
      cases h
      exact ⟨bv, hw, rfl⟩
    · cases h
  | _ => cases h

theorem scPairs_zip {env : VarEnv} : ∀ (scs : List (VarId × ScalarTy)) (ps : List (ScalarTy × BitVec 64)),
    scs.mapM (scPair env) = some ps → ps = List.zipWith (fun x bv => (x.2, bv)) scs (ps.map Prod.snd)
  | [], ps, h => by simp at h; subst h; rfl
  | p :: scs, ps, h => by
    simp only [List.mapM_cons, bind, Option.bind] at h
    cases hx : scPair env p with
    | none => simp [hx] at h
    | some y =>
      simp only [hx] at h
      cases hr : scs.mapM (scPair env) with
      | none => simp [hr] at h
      | some r =>
        simp only [hr, pure, Option.some.injEq] at h
        subst h
        obtain ⟨x, s⟩ := p
        obtain ⟨bv, -, rfl⟩ := scPair_spec hx
        simp only [List.map_cons, List.zipWith_cons_cons]
        rw [← scPairs_zip scs r hr]

theorem ctorSetScalarShim_prefix {s : ScalarTy} {sym : String} {w : IntWidth}
    (h : ctorSetScalarShim? s = some (sym, w)) : sym.startsWith "lean_native_rt_" = true := by
  cases s <;> simp [ctorSetScalarShim?] at h <;> (obtain ⟨rfl, rfl⟩ := h; simp)

theorem valBits_agree {φ φ' : AddrMap} {n : Nat} {v : Val} {p : BitVec 64} (hag : ∀ b, b < n → φ' b = φ b)
    (hv : ∀ c, v = .ptr c → c < n) (h : ValBits φ v p) : ValBits φ' v p := by
  cases v with
  | ptr c => show p = BitVec.ofNat 64 (φ' c); rw [hag c (hv c rfl)]; exact h
  | _ => exact h

/-- Changing `φ` outside the addresses `env` can mention keeps the invariant. -/
theorem EnvLLO.agree {φ φ' st env σ n} (hE : EnvLLO φ st env σ) (hag : ∀ b, b < n → φ' b = φ b)
    (hP : EnvPtrs env n) : EnvLLO φ' st env σ := by
  intro x ty op h
  obtain ⟨v, h1, h2, h4⟩ := hE x ty op h
  refine ⟨v, h1, ?_, h4⟩
  cases ty with
  | obj => obtain ⟨p, hp, he⟩ := h2; exact ⟨p, valBits_agree hag (fun c hc => hP x c (hc ▸ h1)) hp, he⟩
  | scalar s => exact h2
  | unit => exact h2

/-- **`alloc` at the code level.** The lowered `alloc dst tag objs scs` (fresh register, then
`emitCtorInitSeq`) runs from `EnvLLO φ` and `HeapMemS φ` to `EnvLLO φ'` and `HeapMemS φ'` for the
source heap after `heapAlloc`. `φ'` extends `φ` below `h.nextAddr`. -/
theorem alloc_env_step {oracle : Oracle} (hA : ShimAllocS oracle) (hC : ShimCSet oracle) (hS : ShimSSet oracle)
    {mod_ : LLVMModule} (hM : NoShimFns mod_) (k : Nat) {φ : AddrMap} {st st1 : LowerState} {env : VarEnv}
    {σ : ExecState} {dst : VarId} {tag : Nat} {objs : List VarId} {scs : List (VarId × ScalarTy)}
    {ins : List LLVMInstr} {objVals : List Val} {scPairs : List (ScalarTy × BitVec 64)} {v : Val} {h h' : Heap}
    (hE : EnvLLO φ st env σ) (hP : EnvPtrs env h.nextAddr)
    (he : emitCtorInitSeq (st.freshVarReg dst).2 none (varReg dst st.nextTmp) tag objs scs = some (ins, st1))
    (HS : HeapMemS φ h σ.mem) (hPB : PtrsBelow h)
    (hov : objs.mapM env.lookup? = some objVals) (hsv : scs.mapM (scPair env) = some scPairs)
    (hroom : σ.mem.nextAlloc + 16 + 8 * objs.length + scBytes scPairs < 2 ^ 63)
    (hsz : objs.length * 8 + scBytes scPairs < 2 ^ 31)
    (hal : heapAlloc h tag objVals scPairs = some (v, h')) :
    ∃ σ' φ', execInstrsBy (RC oracle mod_ k) σ ins = .inr σ' ∧ HeapMemS φ' h' σ'.mem ∧ PtrsBelow h' ∧
      EnvLLO φ' (st1.bindVar dst .obj (.reg (varReg dst st.nextTmp))) (env.bind dst v) σ' ∧
      EnvPtrs (env.bind dst v) h'.nextAddr ∧ σ'.globals = σ.globals ∧ (∀ b, b < h.nextAddr → φ' b = φ b) := by
  have hzip := scPairs_zip scs scPairs hsv
  obtain ⟨hlo, ho1⟩ := mapM_opt_spec _ _ _ hov
  obtain ⟨hlp, ho2⟩ := mapM_opt_spec _ _ _ hsv
  have hfresh : ∀ r, RegBelow st.nextTmp r → varReg dst st.nextTmp ≠ r := fun r hr => varReg_fresh hr dst
  -- operands evaluated in a state whose registers extend `σ`'s by the fresh destination
  have hold : ∀ op (s' : ExecState) (y : LLVMVal), OpOld st.nextTmp op →
      s'.regs = (varReg dst st.nextTmp, y) :: σ.regs → evalOperand s' op = evalOperand σ op := by
    intro op s' y ho hr
    rw [evalOperand_regs (σ := bindReg σ (varReg dst st.nextTmp) y) hr ho, evalOperand_bindReg_old σ ho hfresh]
  have hobj : ∀ (i : Nat) x op q w, objs[i]? = some x → (st.freshVarReg dst).2.lookupVar? x = some (.obj, op) →
      (objVals.map (valWord φ))[i]? = some q → objVals[i]? = some w → ValBits φ w q ∧
      ∀ (s' : ExecState) (y : LLVMVal), s'.regs = (varReg dst st.nextTmp, y) :: σ.regs →
        s'.globals = σ.globals → evalTypedOperand s' (.ptr 0) op = .ptr q := by
    intro i x op q w hx hlx hq hw
    obtain ⟨y, hy, hey⟩ := ho1 i x hx
    rw [hw] at hy
    cases hy
    obtain ⟨v', hv', ⟨p, hp, hpe⟩, ho⟩ := hE.obj hlx
    rw [hey] at hv'
    cases hv'
    rw [List.getElem?_map, hw] at hq
    cases hq
    obtain ⟨rfl, hb⟩ := valBits_eq hp
    exact ⟨hb, fun s' y hr _ => by rw [evalTyped_old s' _ ho, hold op s' y ho hr, hpe]⟩
  have hsc : ∀ (i : Nat) x s op bv, scs[i]? = some (x, s) → (st.freshVarReg dst).2.lookupVar? x = some (.scalar s, op) →
      (scPairs.map Prod.snd)[i]? = some bv →
      ∀ (s' : ExecState) (y : LLVMVal), s'.regs = (varReg dst st.nextTmp, y) :: σ.regs → s'.globals = σ.globals →
        evalTypedOperand s' (.int (intWidthOfScalar s)) op =
          .bits (intWidthOfScalar s) (BitVec.ofNat (intWidthOfScalar s).bits bv.toNat) := by
    intro i x s op bv hx hlx hb s' y hr _
    obtain ⟨yp, hyp, hf⟩ := ho2 i (x, s) hx
    obtain ⟨b, hxb, rfl⟩ := scPair_spec hf
    rw [List.getElem?_map, hyp] at hb
    cases hb
    obtain ⟨w, hw, hll, hn, ho⟩ := hE.scalar hlx
    rw [hxb] at hw
    cases hw
    obtain ⟨-, hll⟩ := hll
    have hn' : s.clamp b = b := hn
    rw [evalTyped_old s' _ ho, hold op s' y ho hr, hll]
    simp only [hn']
  have hlb : (scPairs.map Prod.snd).length = scs.length := by rw [List.length_map]; exact hlp
  have hlq : (objVals.map (valWord φ)).length = objs.length := by rw [List.length_map]; exact hlo
  rw [hzip] at hroom hsz hal
  obtain ⟨σ', lv, φ', hx, hregs, hglob, HS', hPB', hrel, hag⟩ :=
    ctorInit_instrs_sim hA hC hS mod_ k (hM _ (by simp)) (hM _ (by simp))
      (fun s sym w hs => hM _ (ctorSetScalarShim_prefix hs)) he σ objVals _ _ hlo hlq hlb hobj hsc HS hPB
      hroom hsz hal
  have hvn : v = .ptr h.nextAddr ∧ h'.nextAddr = h.nextAddr + 1 := by
    simp only [heapAlloc] at hal
    split at hal
    · cases hal
    · simp only [Option.some.injEq, Prod.mk.injEq] at hal
      obtain ⟨rfl, rfl⟩ := hal
      exact ⟨rfl, rfl⟩
  obtain ⟨s1, s2, s3, -⟩ := emitCtorInitSeq_st he
  have hE1 := (hE.agree hag hP).bindNew (σ' := σ') (d := dst) (ty := .obj) (v := v) (n := st.nextTmp + 1)
    (Nat.le_succ _) (Or.inl ⟨dst, st.nextTmp, Nat.lt_succ_self _, rfl⟩)
    (fun op ho => hold op σ' lv ho hregs) (by
      have hlv : evalOperand σ' (.reg (varReg dst st.nextTmp)) = lv := by
        simp [evalOperand, lookupReg, hregs]
      rw [hlv]; exact hrel)
  refine ⟨σ', φ', hx, HS', hPB', hE1.congr (by simp [LowerState.bindVar, s1, LowerState.freshVarReg])
    (by simp [LowerState.bindVar, s2, LowerState.freshVarReg])
    (by simp [LowerState.bindVar, s3, LowerState.freshVarReg]), ?_, hglob, hag⟩
  have hn2 := hvn.2
  refine (hP.mono (by rw [hn2]; exact Nat.le_succ _)).bind (fun c hc => ?_)
  rw [hvn.1] at hc
  cases hc
  rw [hn2]; exact Nat.lt_succ_self _

end LeanNative.Proofs.Lowering.ObjRel
