import LeanNative.Proofs.Lowering.LowerLabels

/-!
# Track B: internal calls, discharged

`callModOK` is a decidable check on a module:
- `lfModule`;
- the types it mentions (`modTys`) are pairwise distinct after `llvmTypeOfLNIR` (`tyInj`), which
  rules out the `usize`/`i64` and `unit`/`i8` aliasing;
- every body is in `tCode` with callees restricted to declarations earlier in the call order
  `topo m` (computed, then checked), and binds only types in `modTys m`;
- signatures use only those types, and no declaration name starts with `llvm.`.

`callsim_ind` discharges `CallSim` for `runCallWith` by induction on the position in the call
order, pairing callee block fuel `k + 1` with the call runner `runCallWith ll k`.
`lower_sim_call_closed` is the module theorem with no call hypothesis.
-/

namespace LeanNative.Proofs.Lowering.LowerSim

open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Backend.LLVMAst LeanNative.Backend.LLVMLower
open LeanNative.Semantics LeanNative.Backend.TargetIR LeanNative.Proofs.Passes.ModRefines

/-! ### Checks -/

/-- `llvmTypeOfLNIR` is injective on `T`. -/
def tyInj (T : List LNIRType) : Bool :=
  T.all fun a => T.all fun b => !decide (llvmTypeOfLNIR a = llvmTypeOfLNIR b) || decide (a = b)

theorem tyInj_eq {T a b} (h : tyInj T = true) (ha : a ∈ T) (hb : b ∈ T)
    (he : llvmTypeOfLNIR a = llvmTypeOfLNIR b) : a = b := by
  simp only [tyInj, List.all_eq_true] at h
  have := h a ha b hb
  simpa [he] using this

theorem map_inj {T : List LNIRType} (h : tyInj T = true) : ∀ (as bs : List LNIRType),
    (∀ t ∈ as, t ∈ T) → (∀ t ∈ bs, t ∈ T) → as.map llvmTypeOfLNIR = bs.map llvmTypeOfLNIR → as = bs
  | [], [], _, _, _ => rfl
  | a :: as, b :: bs, ha, hb, he => by
    simp only [List.map_cons, List.cons.injEq] at he
    rw [tyInj_eq h (ha a (by simp)) (hb b (by simp)) he.1,
      map_inj h as bs (fun t ht => ha t (by simp [ht])) (fun t ht => hb t (by simp [ht])) he.2]
  | [], _ :: _, _, _, he => by simp at he
  | _ :: _, [], _, _, he => by simp at he

mutual
/-- The types bound in tree-shaped code. -/
def cTys : Code → List LNIRType
  | .letLit _ t _ k => t :: cTys k
  | .letOp _ t _ _ k => t :: cTys k
  | .call _ t _ _ k => t :: cTys k
  | .guard _ f r => cTys f ++ cTys r
  | .cases _ alts _ => aTys alts
  | _ => []
def aTys : List (Alt Code) → List LNIRType
  | [] => []
  | .litAlt _ b :: r => cTys b ++ aTys r
  | .ctorAlt _ _ _ b :: r => cTys b ++ aTys r
end

/-- All types a module mentions in its signatures and tree-shaped bodies. -/
def modTys (m : Module) : List LNIRType :=
  m.decls.flatMap fun d => d.retTy :: d.params.map (·.ty) ++ cTys d.body

mutual
/-- The callees of tree-shaped code. -/
def cCallees : Code → List String
  | .letLit _ _ _ k => cCallees k
  | .letOp _ _ _ _ k => cCallees k
  | .call _ _ f _ k => f :: cCallees k
  | .guard _ f r => cCallees f ++ cCallees r
  | .cases _ alts _ => aCallees alts
  | _ => []
def aCallees : List (Alt Code) → List String
  | [] => []
  | .litAlt _ b :: r => cCallees b ++ aCallees r
  | .ctorAlt _ _ _ b :: r => cCallees b ++ aCallees r
end

/-- A topological order of the call graph (unverified; `callModOK` checks it). -/
def topo (m : Module) : List String :=
  (List.range (m.decls.length + 1)).foldl (fun acc _ =>
    acc ++ ((m.decls.filter fun d => !acc.contains d.name &&
      (cCallees d.body).all (acc.contains ·)).map (·.name)).eraseDups) []

/-- `f` comes before `n` in `ord`. -/
def before (ord : List String) (n f : String) : Bool := decide (ord.idxOf f < ord.idxOf n)

/-- **The call-admitting fragment.** `lfModule`; the bound types `modTys m` are collision-free at
    the LLVM level; every body is tree-shaped, calls only declarations earlier in `topo m`, and
    binds only types in `modTys m`; signatures use only those types; no name is an LLVM intrinsic. -/
def callModOK (m : Module) : Bool :=
  lfModule m && tyInj (modTys m) && m.decls.all fun d =>
    tCode (before (topo m) d.name) (fun t => decide (t ∈ modTys m)) d.body &&
    d.params.all (fun p => decide (p.ty ∈ modTys m)) && decide (d.retTy ∈ modTys m) &&
    decide ((topo m).idxOf d.name < (topo m).length) && !d.name.startsWith "llvm."

/-! ### Lemmas -/

mutual
theorem tCode_mono {cl cl' : String → Bool} {tp} (hc : ∀ f, cl f = true → cl' f = true) :
    ∀ c, tCode cl tp c = true → tCode cl' tp c = true
  | .ret _, _ => rfl
  | .letLit _ _ (.word _ _) k, h => by
    simp only [tCode, Bool.and_eq_true] at h ⊢; exact ⟨h.1, tCode_mono hc k h.2⟩
  | .letLit _ _ .unit k, h => by
    simp only [tCode, Bool.and_eq_true] at h ⊢; exact ⟨h.1, tCode_mono hc k h.2⟩
  | .letLit _ _ (.imm _) _, h => by simp [tCode] at h
  | .letOp _ _ _ _ k, h => by
    simp only [tCode, Bool.and_eq_true] at h ⊢; exact ⟨h.1, tCode_mono hc k h.2⟩
  | .call _ _ f _ k, h => by
    simp only [tCode, Bool.and_eq_true] at h ⊢
    exact ⟨⟨⟨⟨hc f h.1.1.1.1, h.1.1.1.2⟩, h.1.1.2⟩, h.1.2⟩, tCode_mono hc k h.2⟩
  | .guard _ f r, h => by
    simp only [tCode, Bool.and_eq_true] at h ⊢; exact ⟨⟨h.1.1, tCode_mono hc f h.1.2⟩, tCode_mono hc r h.2⟩
  | .cases _ alts none, h => by
    simp only [tCode, Bool.and_eq_true] at h ⊢; exact ⟨h.1, tAlts_mono hc alts h.2⟩
  | .cases _ _ (some _), h => by simp [tCode] at h
  | .alloc .., h | .reuse .., h | .rcInc .., h | .rcDec .., h
  | .jp .., h | .jmp .., h | .unreachable, h => by simp [tCode] at h
theorem tAlts_mono {cl cl' : String → Bool} {tp} (hc : ∀ f, cl f = true → cl' f = true) :
    ∀ alts, tAlts cl tp alts = true → tAlts cl' tp alts = true
  | [], _ => rfl
  | .litAlt (.word _ _) b :: r, h => by
    simp only [tAlts, Bool.and_eq_true] at h ⊢; exact ⟨tCode_mono hc b h.1, tAlts_mono hc r h.2⟩
  | .litAlt (.imm _) _ :: _, h => by simp [tAlts] at h
  | .litAlt .unit _ :: _, h => by simp [tAlts] at h
  | .ctorAlt .. :: _, h => by simp [tAlts] at h
end

theorem lowerDeclToFn_cc {L E d fuel fn e} (h : lowerDeclToFn L d fuel E = some (fn, e)) :
    fn.cc = .ccc := by
  simp only [lowerDeclToFn, List.forIn_pure_yield_eq_foldl] at h
  split at h
  · simp at h
  · simp only [bind, Option.bind, pure] at h
    split at h
    · simp at h
    · dsimp only at h
      split at h
      · simp at h
      · dsimp only at h
        split at h
        · simp at h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          rw [← h.1]

theorem intrinsic_none {f : String} (hf : f.startsWith "llvm." = false) (args : List LLVMVal) :
    intrinsicResult f args = none ∧ (f == "llvm.trap") = false := by
  refine ⟨?_, ?_⟩
  · unfold intrinsicResult
    split <;> first | rfl | (simp_all; done) | (rename_i h; simp at hf)
  · cases h : f == "llvm.trap"
    · rfl
    · simp at h; subst h; simp at hf

theorem CallSim.mono {R prog tp ok ok' L} (hok : ∀ f, ok' f = true → ok f = true)
    (h : CallSim R prog tp ok L) : CallSim R prog tp ok' L :=
  fun σ r ty f f' pTys rTy tys vals hh Qmid lvs ho => h σ r ty f f' pTys rTy tys vals hh Qmid lvs (hok f ho)

theorem CallSim.nil (R prog tp ok) : CallSim R prog tp ok [] := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ h; simp at h

theorem tys_args : ∀ (ps : List Param) vals lvs, TysLL (ps.map (·.ty)) vals lvs →
    ArgsLL ps vals lvs ∧ ArgsNorm vals
  | [], [], [], _ => ⟨trivial, fun _ h => by simp at h⟩
  | p :: ps, v :: vs, a :: as, ⟨h1, h2, h3⟩ => by
    obtain ⟨e1, e2⟩ := tys_args ps vs as h3
    exact ⟨⟨h1, e1⟩, fun x hx => by
      simp at hx; rcases hx with rfl | hx; exact h2; exact e2 x hx⟩
  | [], _ :: _, _, h | [], [], _ :: _, h | _ :: _, [], _, h | _ :: _, _ :: _, [], h => by
    simp [TysLL] at h

theorem sigs_find {m : Module} {f f' pTys rTy} (h : (sigsOf m).find? (·.1 == f) = some (f', pTys, rTy)) :
    ∃ d, m.decls.find? (·.name == f) = some d ∧ pTys = d.params.map (·.ty) ∧ rTy = d.retTy := by
  unfold sigsOf at h
  rw [List.find?_map] at h
  cases hd : m.decls.find? (fun d => d.name == f) with
  | none =>
    have : List.find? ((fun x => x.1 == f) ∘ fun d : Decl => (d.name, d.params.map (·.ty), d.retTy)) m.decls = none := hd
    rw [this] at h; cases h
  | some d =>
    have : List.find? ((fun x => x.1 == f) ∘ fun d : Decl => (d.name, d.params.map (·.ty), d.retTy)) m.decls = some d := hd
    rw [this] at h
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨d, rfl, h.2.1.symm, h.2.2.symm⟩

theorem fn_of_decl {m ll d} (hl : lowerModuleFrag m = some ll) (hlf : lfModule m = true) (hd : d ∈ m.decls) :
    ∃ fn e, ll.fns.find? (·.name == d.name) = some fn ∧ lowerDeclToFn (sigsOf m) d 4096 m.externSigs = some (fn, e) := by
  rw [lowerModuleFrag_accepts hlf] at hl
  simp only [lowerModuleChecked, Option.bind] at hl
  cases ha : assembleModule m with
  | none => simp [ha] at hl
  | some l0 =>
    simp only [ha] at hl
    rw [verify_eq hl]
    obtain ⟨-, hnds, hsrc, hall⟩ := assemble_inv ha
    obtain ⟨⟨fn, e⟩, hx, hmem⟩ := hall d hd
    cases hf : l0.fns.find? (·.name == d.name) with
    | none =>
      have := List.find?_eq_none.1 hf fn hmem
      simp [lowerDeclToFn_name hx] at this
    | some fn' =>
      have hm' := List.mem_of_find?_eq_some hf
      have hn' : fn'.name = d.name := by simpa using List.find?_some hf
      obtain ⟨d', hd', e', hle'⟩ := hsrc fn' hm'
      have : d' = d := eq_of_name _ hnds d' hd' d hd (by rw [← lowerDeclToFn_name hle', hn'])
      subst this
      exact ⟨fn', e', rfl, hle'⟩

/-- **The call hypothesis, discharged by induction on the position in the call order.** -/
theorem callsim_ind (ext : ExtOracle) {m ll} (hchk : callModOK m = true) (hl : lowerModuleFrag m = some ll) :
    ∀ i k, 4097 * i ≤ k → CallSim (runCallWith ll k) (progOf ext m) (fun t => decide (t ∈ modTys m))
      (fun f => decide ((topo m).idxOf f < i)) (sigsOf m) := by
  simp only [callModOK, Bool.and_eq_true, List.all_eq_true] at hchk
  obtain ⟨⟨hlf, hinj⟩, hall⟩ := hchk
  intro i
  induction i with
  | zero => intro k _ σ r ty f f' pTys rTy tys vals h Qmid lvs ho; simp at ho
  | succ i ih =>
    intro k hk σ r ty f f' pTys rTy tys vals h Qmid lvs ho hfind hpt hrt hT hty htl hsem
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    obtain ⟨d, hd, rfl, rfl⟩ := sigs_find hfind
    have hdm : d ∈ m.decls := List.mem_of_find?_eq_some hd
    have hname : d.name = f := by simpa using List.find?_some hd
    obtain ⟨⟨⟨⟨htc, hps⟩, hret⟩, hord⟩, hllvm⟩ := hall d hdm
    have hps' : ∀ p ∈ d.params, decide (p.ty ∈ modTys m) = true := by
      simpa only [List.all_eq_true] using hps
    rcases hsem with ⟨d', env, hd', hb, hO⟩ | ⟨hd', -⟩
    · have hd'' : m.decls.find? (·.name == f) = some d' := hd'
      rw [hd] at hd''; cases hd''
      have htys : tys = d.params.map (·.ty) :=
        map_inj hinj _ _ (fun t ht => by simpa using hT t ht)
          (fun t ht => by obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ht; simpa using hps' p hp) hpt.symm
      subst htys
      obtain ⟨hA, hN⟩ := tys_args d.params vals lvs htl
      have hty' : ty = d.retTy := tyInj_eq hinj (by simpa using hty) (by simpa using hret) hrt.symm
      obtain ⟨fn, e, hfn, hle⟩ := fn_of_decl hl hlf hdm
      have hext : m.externSigs = [] := by
        simp only [lfModule, Bool.and_eq_true, List.isEmpty_iff] at hlf; exact hlf.1
      have HC' : CallSim (runCallWith ll k') (progOf ext m) (fun t => decide (t ∈ modTys m))
          (before (topo m) d.name) (sigsOf m) ∧ CallSim (runCallWith ll k') (progOf ext m)
          (fun t => decide (t ∈ modTys m)) (before (topo m) d.name) m.externSigs := by
        refine ⟨CallSim.mono ?_ (ih k' (by omega)), by rw [hext]; exact CallSim.nil _ _ _ _⟩
        intro g hg
        simp only [before, decide_eq_true_eq] at hg ⊢
        simp only [decide_eq_true_eq] at ho
        rw [← hname] at ho; omega
      obtain ⟨entry, rest, σc, lv, mem', v, ty', hfb, hbind, hex, hQ, hv, hlt, htp', hvn⟩ :=
        tree_decl_sim (runCallWith ll k') σ.mem σ.globals HC' htc hps' hle (tree_decl_labels htc hle)
          hA hN hb hO
      have : ty' = d.retTy := tyInj_eq hinj (by simpa using htp') (by simpa using hret) hlt
      subst this; subst hty'
      refine ⟨lv, mem', v, ?_, hQ, hv, hvn⟩
      obtain ⟨hi1, hi2⟩ := intrinsic_none (f := d.name) (by simpa using hllvm) lvs
      have hcc := lowerDeclToFn_cc hle
      subst hname
      simp [runCallWith, hi1, hi2, hfn, hcc, hfb, hbind, hex k' (by omega)]
    · have hd'' : m.decls.find? (·.name == f) = none := hd'
      rw [hd] at hd''; cases hd''

/-- **The module-level simulation for call-admitting tree-shaped modules, with no call
    hypothesis.** The only premise beyond lowering is the decidable check `callModOK m`. -/
theorem lower_sim_call_closed (ext : ExtOracle) {m ll} (hchk : callModOK m = true)
    (hl : lowerModuleFrag m = some ll) :
    ∀ d fn vals args env h Q, m.decls.find? (·.name == d.name) = some d →
      ll.fns.find? (·.name == d.name) = some fn → ArgsLL d.params vals args → ArgsNorm vals →
      bindParamList d.params vals [] = some env → OmniEval (progOf ext m) env [] h d.body Q →
      ∀ k, 4097 * (topo m).length + 4096 ≤ k → ∃ lv v ty, execFn ll fn args (k + 1) = .returned (some lv) ∧
        Q v h ∧ ValLL ty v lv ∧ llvmTypeOfLNIR ty = llvmTypeOfLNIR d.retTy := by
  have hc := hchk
  simp only [callModOK, Bool.and_eq_true, List.all_eq_true] at hc
  obtain ⟨⟨hlf, -⟩, hall⟩ := hc
  have hfrag : (lfModule m && m.decls.all (fun d => tCode (fun f => decide ((topo m).idxOf f < (topo m).length))
      (fun t => decide (t ∈ modTys m)) d.body)) = true := by
    simp only [Bool.and_eq_true, List.all_eq_true]
    refine ⟨hlf, fun d hd => tCode_mono ?_ _ (hall d hd).1.1.1.1⟩
    intro g hg
    have := (hall d hd).1.2
    simp only [before, decide_eq_true_eq] at hg this ⊢
    omega
  exact lower_sim_gen ext _ _ (4097 * (topo m).length + 4096) (by omega) hfrag hl
    (frag_labels _ _ hfrag hl)
    (fun d hd p hp => (hall d hd).1.1.1.2 p hp)
    (fun k hk => ⟨callsim_ind ext hchk hl _ (k + 1) (by omega), by
      have hext : m.externSigs = [] := by
        simp only [lfModule, Bool.and_eq_true, List.isEmpty_iff] at hlf; exact hlf.1
      rw [hext]; exact CallSim.nil _ _ _ _⟩)

end LeanNative.Proofs.Lowering.LowerSim
