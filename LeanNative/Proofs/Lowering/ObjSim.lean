import LeanNative.Proofs.Lowering.ObjInvAlloc
import LeanNative.Proofs.Lowering.ObjScalarOps
import LeanNative.Proofs.Lowering.ObjUnbox8

/-!
# Track B (object lowering 23/n): the straight-line object simulation `obj_sim`

This file composes the per-construct steps (#208 letOps, #213 `rcDec`, #210 `alloc`, #211 calls)
into a simulation for the straight-line object fragment `sCodeO`. It covers the `___boxed`
wrappers: unbox the arguments (`projScalar` or `unbox`), `rcDec` them, call the scalar worker, box
the result (`alloc`), then `ret`.

Allocation room: the fragment checks syntactically that a path has at most one `alloc`, followed
only by a pure tail (`pCodeO`: read-only object `letOp`s, then `ret`). The room premise is
`σ.mem.nextAlloc + allocBudget c < 2^63`. It survives `rcDec` (`dec_nextAlloc`, from
`ShimDecNA`), calls (`call_mem`, from `MemFrame`) and letOps (memory unchanged). The pure tail
after the allocation needs neither room nor `HInv` (`pure_sim`).
-/

namespace LeanNative.Proofs.Lowering.ObjRel

open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Semantics LeanNative.Backend.TargetIR
open LeanNative.Backend.LLVMAst LeanNative.Backend.LLVMLower LeanNative.Proofs.Lowering.LowerSim
open LeanNative.Proofs.Lowering.RcSplit LeanNative.Proofs.Passes.HeapRename

theorem call_mem {R : RunCall} {ok : String → Bool} {σ σ' : ExecState} {r : RegName} {t : LLVMType}
    {f : String} {argPairs : List (LLVMType × Operand)} (hMF : MemFrame R ok) (hok : ok f = true)
    (hx : execInstrsBy R σ [.call (some r) t f argPairs] = .inr σ') : σ'.mem = σ.mem := by
  simp only [execInstrsBy, stepInstrBy] at hx
  split at hx
  · simp at hx
  · rename_i s hR
    simp at hx
    subst hx; exact hMF _ _ _ _ _ _ hok hR

theorem dec_nextAlloc {oracle : Oracle} (hD : ShimDecNA oracle) {mod_ : LLVMModule} (hM : NoShimFns mod_)
    (k : Nat) (op : Operand) (cc : CallingConv) :
    ∀ n (σ σ' : ExecState), execInstrsBy (RC oracle mod_ k) σ (List.replicate n (decCall op cc)) = .inr σ' →
      σ'.mem.nextAlloc ≤ σ.mem.nextAlloc := by
  intro n
  induction n with
  | zero => intro σ σ' hx; simp [execInstrsBy] at hx; subst hx; exact Nat.le_refl _
  | succ n ih =>
    intro σ σ' hx
    rw [List.replicate_succ, execInstrsBy] at hx
    have hnf := hM "lean_native_rt_dec" (by simp)
    simp only [decCall, stepInstrBy, List.map] at hx
    simp [runCallWith, intrinsicResult, hnf] at hx
    cases ho : oracle "lean_native_rt_dec" [evalTypedOperand σ (LLVMType.ptr 0) op] σ.mem with
    | none => simp [ho] at hx
    | some er =>
      simp only [ho] at hx
      exact Nat.le_trans (ih _ _ hx) (hD _ _ _ ho)

/-- The read-only object `letOp`s the straight-line object fragment admits. -/
def sOpOK : PrimOp → List VarId → Bool
  | .projObj _, [_] => true
  | .projScalar _ _, [_] => true
  | .box s, [_] => decide (s = .i32)
  | .unbox s, [_] => decide (s = .i32) || decide (s = .i8)
  | _, _ => false

/-- The oracle clauses the object fragment uses. -/
def ObjShims (oracle : Oracle) : Prop :=
  ShimOwn oracle ∧ ShimMono oracle ∧ ShimProj oracle ∧ ShimSGet oracle ∧ ShimBox32 oracle ∧
    ShimAllocS oracle ∧ ShimCSet oracle ∧ ShimSSet oracle ∧ ShimDecNA oracle

theorem opO_step {oracle : Oracle} (hS : ObjShims oracle) {mod_ : LLVMModule} (hM : NoShimFns mod_) (k : Nat)
    {st st1 : LowerState} {d : VarId} {ty : LNIRType} {op : PrimOp} {args : List VarId} {ins : List LLVMInstr}
    (hok : sOpOK op args = true) (hl : lowerPrimOp st d ty op args = some (ins, st1)) :
    OpStepO oracle mod_ k st st1 d op args ins := by
  obtain ⟨hO, -, hP, hG, hB, -⟩ := hS
  rcases args with _ | ⟨a, _ | ⟨_, _⟩⟩ <;> cases op <;> simp [sOpOK] at hok
  case cons.nil.projObj => exact projObj_step hP hM k hl
  case cons.nil.projScalar => exact projScalar_step hG hM k hl
  case cons.nil.box => subst hok; exact box32_step hB hM k hl
  case cons.nil.unbox =>
    rcases hok with rfl | rfl
    · exact unbox32_step hB hM k hl
    · exact unbox8_step hO hM k hl

theorem opO_ptrs {op : PrimOp} {args : List VarId} {vals : List Val} {h : Heap} {v : Val}
    (hok : sOpOK op args = true) (hP : PtrsBelow h) (hE : evalPrimOp op vals h = some v) :
    ∀ c, v = .ptr c → c < h.nextAddr := by
  rcases args with _ | ⟨a, _ | ⟨_, _⟩⟩ <;> cases op <;> simp [sOpOK] at hok
  case cons.nil.projObj => exact projObj_ptrs hP hE
  case cons.nil.projScalar =>
    intro c hc; subst hc
    match vals, hE with
    | [.ptr a], hE =>
      simp only [evalPrimOp, Option.bind_eq_bind, Option.bind_eq_some_iff] at hE
      obtain ⟨o, -, hE⟩ := hE
      split at hE
      · cases hE
      · revert hE; cases lookupScalarAtByte? _ _ _ <;> simp
  all_goals
    intro c hc; subst hc
    match vals, hE with
    | [.word _ _], hE => simp only [evalPrimOp] at hE; first | (split at hE <;> cases hE) | cases hE
    | [.imm _], hE => simp only [evalPrimOp] at hE; first | (split at hE <;> cases hE) | cases hE

/-- Object and scalar `letOp`s of the straight-line object fragment. -/
def oOK (op : PrimOp) (args : List VarId) : Bool := sOpOK op args || opL op args

theorem oO_step {oracle : Oracle} (hS : ObjShims oracle) {mod_ : LLVMModule} (hM : NoShimFns mod_) (k : Nat)
    {st st1 : LowerState} {d : VarId} {ty : LNIRType} {op : PrimOp} {args : List VarId} {ins : List LLVMInstr}
    (hok : oOK op args = true) (hl : lowerPrimOp st d ty op args = some (ins, st1)) :
    OpStepO oracle mod_ k st st1 d op args ins := by
  simp only [oOK, Bool.or_eq_true] at hok
  rcases hok with hok | hok
  · exact opO_step hS hM k hok hl
  · obtain ⟨a1, a2, a3, a4, a5, a6⟩ := op_stepL hok hl
    exact ⟨a1, a2, a3, a4, a5, fun φ h env σ vals v hE _ hargs hev => a6 _ φ env σ h vals v hE hargs hev⟩

theorem mapM_ptrs {env : VarEnv} {n : Nat} (hP : EnvPtrs env n) :
    ∀ (args : List VarId) vals, args.mapM env.lookup? = some vals → ∀ c, Val.ptr c ∈ vals → c < n
  | [], vals, h => by simp at h; subst h; simp
  | a :: as, vals, h => by
    simp only [List.mapM_cons, bind, Option.bind] at h
    cases ha : env.lookup? a with
    | none => simp [ha] at h
    | some va =>
      cases hs : as.mapM env.lookup? with
      | none => simp [ha, hs] at h
      | some vs =>
        simp [ha, hs] at h; subst h
        intro c hc
        simp only [List.mem_cons] at hc
        rcases hc with hc | hc
        · exact hP a c (by rw [ha, hc])
        · exact mapM_ptrs hP as vs hs c hc

theorem opL_ptrs {op : PrimOp} {args : List VarId} {vals : List Val} {h : Heap} {v : Val}
    (hok : opL op args = true) (hV : ∀ c, Val.ptr c ∈ vals → c < h.nextAddr)
    (hE : evalPrimOp op vals h = some v) : ∀ c, v = .ptr c → c < h.nextAddr := by
  intro c hc; subst hc
  rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩ <;> cases op <;> simp [opL, isBin] at hok
  case cons.nil.copy =>
    rcases vals with _ | ⟨x, _ | ⟨_, _⟩⟩ <;> simp [evalPrimOp] at hE
    exact hV c (by simp [hE.2])
  all_goals
    rcases vals with _ | ⟨x, _ | ⟨y, _ | ⟨_, _⟩⟩⟩ <;> (try cases x) <;> (try cases y) <;> simp [evalPrimOp] at hE

theorem oO_ptrs {op : PrimOp} {args : List VarId} {vals : List Val} {h : Heap} {v : Val}
    (hok : oOK op args = true) (hP : PtrsBelow h) (hV : ∀ c, Val.ptr c ∈ vals → c < h.nextAddr)
    (hE : evalPrimOp op vals h = some v) : ∀ c, v = .ptr c → c < h.nextAddr := by
  simp only [oOK, Bool.or_eq_true] at hok
  rcases hok with hok | hok
  · exact opO_ptrs hok hP hE
  · exact opL_ptrs hok hV hE

/-- A pure object tail: read-only object `letOp`s, then `ret`. -/
def pCodeO : Code → Bool
  | .ret _ => true
  | .letLit _ _ (.word _ _) k => pCodeO k
  | .letOp _ _ op args k => oOK op args && pCodeO k
  | _ => false

/-- The `ret` of a straight-line object block. -/
theorem ret_simO {rt : LLVMType} {R : RunCall} {prog : ProgEnv} {J : JPEnv} {fuel : Nat} {lbl : BlockLabel}
    {acc : List LLVMInstr} {st st' : LowerState} {x : VarId} {env : VarEnv} {h : Heap} {Q : Val → Heap → Prop}
    {σ : ExecState} {φ : AddrMap}
    (hl : lowerCodeCFG rt (fuel + 1) lbl [] acc st (.ret x) = some st') (hE : EnvLLO φ st env σ)
    (hO : OmniEval prog env J h (.ret x) Q) :
    ∃ op ty v, st'.blocks = st.blocks ++ [{ label := lbl, phis := [], body := acc ++ [], term := .ret (some (rt, op)) }] ∧
      execInstrsBy R σ [] = .inr σ ∧ Q v h ∧ VRel φ ty v (evalTypedOperand σ rt op) ∧
      llvmTypeOfLNIR ty = rt ∧ st'.allJps = st.allJps := by
  cases hx : st.lookupVar? x with
  | none => simp [lowerCodeCFG, hx] at hl
  | some p =>
    obtain ⟨ty, op⟩ := p
    simp [lowerCodeCFG, hx, LowerState.addBlock] at hl
    obtain ⟨hty, rfl⟩ := hl
    cases hO with
    | ret hv _ hQ =>
      obtain ⟨v', h1, h2, h3⟩ := hE x ty op hx
      rw [hv] at h1; cases h1
      exact ⟨op, ty, _, by simp, rfl, hQ, by rw [evalTyped_old σ rt h3]; exact h2, hty, rfl⟩

/-- **Pure object tails** lower to one `ret` block that computes a related value. Memory and heap
    are unchanged. -/
theorem pure_sim (rt : LLVMType) {oracle : Oracle} (hS : ObjShims oracle) {mod_ : LLVMModule}
    (hM : NoShimFns mod_) (k : Nat) (prog : ProgEnv) (J : JPEnv) :
    ∀ fuel lbl acc st c st' env h Q σ φ, pCodeO c = true →
      lowerCodeCFG rt fuel lbl [] acc st c = some st' → EnvLLO φ st env σ → HeapMemS φ h σ.mem →
      OmniEval prog env J h c Q →
      ∃ more op ty v σ', st'.blocks = st.blocks ++
          [{ label := lbl, phis := [], body := acc ++ more, term := .ret (some (rt, op)) }] ∧
        execInstrsBy (RC oracle mod_ k) σ more = .inr σ' ∧ Q v h ∧ VRel φ ty v (evalTypedOperand σ' rt op) ∧
        HeapMemS φ h σ'.mem ∧ llvmTypeOfLNIR ty = rt ∧ st'.allJps = st.allJps := by
  intro fuel
  induction fuel with
  | zero => intro lbl acc st c st' env h Q σ φ _ hl; simp [lowerCodeCFG] at hl
  | succ n ih =>
    intro lbl acc st c st' env h Q σ φ hc hl hE H hO
    cases c
    case ret x =>
      obtain ⟨op, ty, v, hb, hx, hQ, hv, ht, hj⟩ := ret_simO (R := RC oracle mod_ k) hl hE hO
      exact ⟨[], op, ty, v, σ, hb, hx, hQ, hv, H, ht, hj⟩
    case letLit dst ty lit c =>
      cases lit with
      | word s bv =>
        by_cases hty : ty = .scalar s
        · subst hty
          simp [lowerCodeCFG] at hl
          simp only [pCodeO] at hc
          cases hO with
          | letLit hk =>
            have hE' := EnvLLO.bindConst (d := dst) (ty := .scalar s) (op := constWordOp s bv)
              (v := evalLit (.word s bv)) hE
              ⟨by simp [evalLit, ValLL, evalOperand, constWordOp, BitVec.ofNat_toNat],
                by simp [evalLit, ValNorm, clamp_idem]⟩ ⟨_, _, rfl⟩
            exact ih lbl acc (st.bindVar _ _ _) c st' _ h Q σ φ hc hl hE' H hk
        · simp [lowerCodeCFG, hty] at hl
      | _ => simp [pCodeO] at hc
    case letOp dst ty op args c =>
      simp only [pCodeO, Bool.and_eq_true] at hc
      cases hp : lowerPrimOp st dst ty op args with
      | none => simp [lowerCodeCFG, hp] at hl
      | some p =>
        obtain ⟨ins, st1⟩ := p
        simp [lowerCodeCFG, hp] at hl
        obtain ⟨-, hb, hj, -, -, hstep⟩ := oO_step hS hM k hc.1 hp
        cases hO with
        | letOp hargs hprim hk =>
          obtain ⟨σ1, hx1, hE1, hm, -⟩ := hstep φ h env σ _ _ hE H hargs hprim
          obtain ⟨more, op', ty', v', σ', hb', hx', hQ, hv, H', ht, hj'⟩ :=
            ih lbl (acc ++ ins) st1 c st' _ h Q σ1 φ hc.2 hl hE1 (by rw [hm]; exact H) hk
          refine ⟨ins ++ more, op', ty', v', σ', ?_, ?_, hQ, hv, H', ht, hj'.trans hj⟩
          · rw [hb', hb]; simp
          · rw [execInstrsBy_append, hx1]; exact hx'
    all_goals simp [pCodeO] at hc

theorem scBytes_le : ∀ ps : List (ScalarTy × BitVec 64), scBytes ps ≤ 8 * ps.length
  | [] => Nat.le_refl 0
  | (s, _) :: rest => by
    have h1 : s.byteSize ≤ 8 := by cases s <;> decide
    have h2 := scBytes_le rest
    simp only [scBytes, List.length_cons]; omega

/-- Bytes the (single) allocation on a straight-line object path needs. -/
def allocBudget : Code → Nat
  | .letLit _ _ _ k => allocBudget k
  | .letOp _ _ _ _ k => allocBudget k
  | .rcDec _ _ k => allocBudget k
  | .call _ _ _ _ k => allocBudget k
  | .alloc _ _ objs scs _ => 24 + 8 * objs.length + 8 * scs.length
  | _ => 0

/-- **The straight-line object fragment.** Read-only object `letOp`s, `rcDec`, calls to admitted
    non-shim callees with a non-unit result, and at most one `alloc`, which must be followed by a
    pure tail (`pCodeO`). The restriction to a single allocation is checked here, syntactically. -/
def sCodeO (ok : String → Bool) : Code → Bool
  | .ret _ => true
  | .letLit _ _ (.word _ _) k => sCodeO ok k
  | .letOp _ _ op args k => oOK op args && sCodeO ok k
  | .rcDec _ _ k => sCodeO ok k
  | .call _ ty f _ k => ok f && ty != .unit && !f.startsWith "lean_native_rt_" && sCodeO ok k
  | .alloc _ _ objs scs k => decide (objs.length * 8 + 8 * scs.length < 2 ^ 31) && pCodeO k
  | _ => false

/-- **Straight-line object simulation.** Code in `sCodeO` lowers to one `ret` block. Run under the
    runtime-shim oracle, its body computes a value related (`VRel`) to every `LNIR0` result, with
    the final heap related to the final memory (`HeapMemS`). -/
theorem obj_sim (rt : LLVMType) {oracle : Oracle} (hS : ObjShims oracle) {mod_ : LLVMModule}
    (hM : NoShimFns mod_) (k : Nat) (prog : ProgEnv) (J : JPEnv) (ok : String → Bool)
    (L E : List (String × List LNIRType × LNIRType))
    (HC : CallSimO (RC oracle mod_ k) prog ok L ∧ CallSimO (RC oracle mod_ k) prog ok E)
    (hMF : MemFrame (RC oracle mod_ k) ok) :
    ∀ fuel lbl acc st c st' env h Q σ φ, sCodeO ok c = true →
      lowerCodeCFG rt fuel lbl [] acc st c = some st' → EnvLLO φ st env σ → EnvPtrs env h.nextAddr →
      HeapMemS φ h σ.mem → HInv h → σ.mem.nextAlloc + allocBudget c < 2 ^ 63 →
      st.localSigs = L → st.externSigs = E → OmniEval prog env J h c Q →
      ∃ more op ty v σ' h' φ', st'.blocks = st.blocks ++
          [{ label := lbl, phis := [], body := acc ++ more, term := .ret (some (rt, op)) }] ∧
        execInstrsBy (RC oracle mod_ k) σ more = .inr σ' ∧ Q v h' ∧
        VRel φ' ty v (evalTypedOperand σ' rt op) ∧ HeapMemS φ' h' σ'.mem ∧
        llvmTypeOfLNIR ty = rt ∧ st'.allJps = st.allJps := by
  intro fuel
  induction fuel with
  | zero => intro lbl acc st c st' env h Q σ φ _ hl; simp [lowerCodeCFG] at hl
  | succ n ih =>
    intro lbl acc st c st' env h Q σ φ hc hl hE hP H hI hR hL hX hO
    cases c
    case ret x =>
      obtain ⟨op, ty, v, hb, hx, hQ, hv, ht, hj⟩ := ret_simO (R := RC oracle mod_ k) hl hE hO
      exact ⟨[], op, ty, v, σ, h, φ, hb, hx, hQ, hv, H, ht, hj⟩
    case letLit dst ty lit c =>
      cases lit with
      | word s bv =>
        by_cases hty : ty = .scalar s
        · subst hty
          simp [lowerCodeCFG] at hl
          simp only [sCodeO] at hc
          cases hO with
          | letLit hk =>
            have hE' := EnvLLO.bindConst (d := dst) (ty := .scalar s) (op := constWordOp s bv)
              (v := evalLit (.word s bv)) hE
              ⟨by simp [evalLit, ValLL, evalOperand, constWordOp, BitVec.ofNat_toNat],
                by simp [evalLit, ValNorm, clamp_idem]⟩ ⟨_, _, rfl⟩
            exact ih lbl acc (st.bindVar _ _ _) c st' _ h Q σ φ hc hl hE'
              (hP.bind (fun c hc => by simp [evalLit] at hc)) H hI hR hL hX hk
        · simp [lowerCodeCFG, hty] at hl
      | _ => simp [sCodeO] at hc
    case letOp dst ty op args c =>
      simp only [sCodeO, Bool.and_eq_true] at hc
      cases hp : lowerPrimOp st dst ty op args with
      | none => simp [lowerCodeCFG, hp] at hl
      | some p =>
        obtain ⟨ins, st1⟩ := p
        simp [lowerCodeCFG, hp] at hl
        obtain ⟨-, hb, hj, hls, hxs, hstep⟩ := oO_step hS hM k hc.1 hp
        cases hO with
        | letOp hargs hprim hk =>
          obtain ⟨σ1, hx1, hE1, hm, -⟩ := hstep φ h env σ _ _ hE H hargs hprim
          obtain ⟨more, op', ty', v', σ', h', φ', hb', hx', hQ, hv, H', ht, hj'⟩ :=
            ih lbl (acc ++ ins) st1 c st' _ h Q σ1 φ hc.2 hl hE1 (hP.bind (oO_ptrs hc.1 hI.1 (mapM_ptrs hP _ _ hargs) hprim))
              (by rw [hm]; exact H) hI (by rw [hm]; exact hR) (hls.trans hL) (hxs.trans hX) hk
          refine ⟨ins ++ more, op', ty', v', σ', h', φ', ?_, ?_, hQ, hv, H', ht, hj'.trans hj⟩
          · rw [hb', hb]; simp
          · rw [execInstrsBy_append, hx1]; exact hx'
    case rcDec src m c =>
      simp only [sCodeO] at hc
      cases hx : st.lookupVar? src with
      | none => simp [lowerCodeCFG, hx] at hl
      | some p =>
        obtain ⟨sty, sop⟩ := p
        cases hO with
        | rcDec hsv hd hk =>
          cases sty with
          | obj =>
            cases m with
            | zero =>
              simp [lowerCodeCFG, hx] at hl
              have := heapRcDec_noop hd (Or.inl rfl); subst this
              exact ih lbl acc st c st' env _ Q σ φ hc hl hE hP H hI hR hL hX hk
            | succ m =>
              cases he : emitRtCall st none .void "lean_native_rt_dec" [(.ptr 0, sop)] with
              | none => simp [lowerCodeCFG, hx, he] at hl
              | some q =>
                obtain ⟨i, st1⟩ := q
                simp [lowerCodeCFG, hx, he] at hl
                obtain ⟨σ1, hx1, H1, hI1, hE1, hP1, -, -⟩ :=
                  rcDec_env_inv hS.1 hS.2.1 hM k hE hP hx he H hI hsv hd
                obtain ⟨rfl, rfl⟩ := emitRtCall_dec he
                have hna := dec_nextAlloc hS.2.2.2.2.2.2.2.2 hM k sop .ccc _ σ σ1 hx1
                obtain ⟨more, op', ty', v', σ', h', φ', hb', hx', hQ, hv, H', ht, hj'⟩ :=
                  ih lbl _ _ c st' env _ Q σ1 φ hc hl hE1 hP1 H1 hI1 (by simp only [allocBudget] at hR; omega)
                    (by unfold LowerState.needExtern; split <;> exact hL)
                    (by unfold LowerState.needExtern; split <;> exact hX) hk
                refine ⟨List.replicate (m + 1) (decCall sop .ccc) ++ more, op', ty', v', σ', h', φ', ?_, ?_, hQ, hv, H', ht,
                  hj'.trans (by unfold LowerState.needExtern; split <;> rfl)⟩
                · rw [hb']; simp [LowerState.needExtern]; split <;> rfl
                · rw [execInstrsBy_append, hx1]; exact hx'
          | scalar _ | unit =>
            simp [lowerCodeCFG, hx] at hl
            have : _ = h := heapRcDec_noop hd (Or.inr (fun a ha => by
              rw [ha] at hsv
              obtain ⟨v', h1, h2, -⟩ := hE src _ _ hx
              rw [hsv] at h1; cases h1; simp [VRel, ValLL] at h2))
            subst this
            exact ih lbl acc st c st' env _ Q σ φ hc hl hE hP H hI hR hL hX hk
    case call dst ty f args c =>
      simp only [sCodeO, Bool.and_eq_true] at hc
      obtain ⟨⟨⟨hok, hu⟩, hf⟩, hk⟩ := hc
      obtain ⟨argPairs, f', pTys, rTy, st1, hap, hsig, hpt, hrt, h1, h2, h3, h4, h5, h6, h7, -, hl'⟩ :=
        lower_call_inv hu hf hl
      have cont : ∀ vals Qmid, args.mapM env.lookup? = some vals → CallSem prog f vals h Qmid →
          (∀ v hMid, Qmid v hMid → OmniEval prog (env.bind dst v) J hMid c Q) →
          ∃ more op ty v σ' h' φ', st'.blocks = st.blocks ++
              [{ label := lbl, phis := [], body := acc ++ more, term := .ret (some (rt, op)) }] ∧
            execInstrsBy (RC oracle mod_ k) σ more = .inr σ' ∧ Q v h' ∧
            VRel φ' ty v (evalTypedOperand σ' rt op) ∧ HeapMemS φ' h' σ'.mem ∧
            llvmTypeOfLNIR ty = rt ∧ st'.allJps = st.allJps := by
        intro vals Qmid hargs hsem hk'
        have hC' : ∃ L', CallSimO (RC oracle mod_ k) prog ok L' ∧ L'.find? (·.1 == f) = some (f', pTys, rTy) := by
          rcases hsig with hs | hs
          · rw [hL] at hs; exact ⟨L, HC.1, hs⟩
          · rw [hX] at hs; exact ⟨E, HC.2, hs⟩
        obtain ⟨L', HCx, hs⟩ := hC'
        obtain ⟨σ1, v, h', φ', hx1, hQm, H1, hI1, hE1, hP1, -⟩ :=
          call_env_step (dst := dst) (ty := ty) HCx hE hP H hI hok hs hap hpt hrt h1 h6 h7 hargs hsem
        have hm := call_mem hMF hok hx1
        obtain ⟨more, op', ty', v', σ', h'', φ'', hb', hx', hQ, hv, H', ht, hj'⟩ :=
          ih lbl _ _ c st' _ h' Q σ1 φ' hk hl' hE1 hP1 H1 hI1 (by rw [hm]; exact hR)
            (h4.trans hL) (h5.trans hX) (hk' v h' hQm)
        refine ⟨[.call (some (varReg dst st.nextTmp)) (llvmTypeOfLNIR ty) f argPairs] ++ more, op', ty', v', σ', h'', φ'', ?_, ?_, hQ, hv, H', ht, ?_⟩
        · rw [hb']; simp [LowerState.bindVar, h2]
        · rw [execInstrsBy_append, hx1]; exact hx'
        · rw [hj']; simp [LowerState.bindVar, h3]
      cases hO with
      | callInternal a b c d e => exact cont _ _ a (Or.inl ⟨_, _, b, c, d⟩) e
      | callExtern a b c e => exact cont _ _ a (Or.inr ⟨b, c⟩) e
    case alloc dst tag objs scs c =>
      simp only [sCodeO, Bool.and_eq_true, decide_eq_true_eq] at hc
      cases he : emitCtorInitSeq { st with nextTmp := st.nextTmp + 1 } none (varReg dst st.nextTmp) tag objs scs with
      | none => simp [lowerCodeCFG, LowerState.freshVarReg, he] at hl
      | some q =>
        obtain ⟨ins, st1⟩ := q
        simp [lowerCodeCFG, LowerState.freshVarReg, he] at hl
        cases hO with
        | alloc hov hsv hal hk =>
          have hsv' : scs.mapM (scPair env) = some _ := hsv
          have hlen := (mapM_opt_spec _ _ _ hsv').1
          have hsb := scBytes_le ‹List (ScalarTy × BitVec 64)›
          simp only [allocBudget] at hR
          obtain ⟨σ1, φ', hx1, H1, -, hE1, -, -, -⟩ :=
            alloc_env_step hS.2.2.2.2.2.1 hS.2.2.2.2.2.2.1 hS.2.2.2.2.2.2.2.1 hM k hE hP he H hI.1 hov hsv'
              (by omega) (by omega) hal
          obtain ⟨more, op', ty', v', σ', hb', hx', hQ, hv, H', ht, hj'⟩ :=
            pure_sim rt hS hM k prog J _ _ _ _ c st' _ _ Q σ1 φ' hc.2 hl hE1 H1 hk
          have hsv := emitCtorInitSeq_st he
          refine ⟨ins ++ more, op', ty', v', σ', _, φ', ?_, ?_, hQ, hv, H', ht, ?_⟩
          · rw [hb']; simp [LowerState.bindVar, hsv.2.2.2.1]
          · rw [execInstrsBy_append, hx1]; exact hx'
          · rw [hj']; simp [LowerState.bindVar, hsv.2.2.2.2.1]
    all_goals simp [sCodeO] at hc

end LeanNative.Proofs.Lowering.ObjRel
