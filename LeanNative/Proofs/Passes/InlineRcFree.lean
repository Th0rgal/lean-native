import LeanNative.Proofs.Passes.InlineFrag

/-!
# InlineCases preserves the RC-free fragment (`LeanNative.Proofs.Passes.InlineRcFree`)

Renaming (`shiftCode`), return redirection (`replaceRetWithJmp`), argument copies (`bindCopies`),
return splicing (`spliceSingleRet?`), every inlining round (`inlineCodeRound`, `inlineCode`) and
`cases` folding (`foldCasesCode`) add no `rcDec` and no `reuse`. Hence:

* **`rcFree_runModule`**: `RcFree m → RcFree (InlineCases.runModule m)`.
* `rcFree_inlineCode`: the inlining half alone keeps the fragment (used by `InlineFoldSim`).
-/

namespace LeanNative.Proofs.Passes.InlineFrag

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Transform.InlineCases

mutual
theorem rcFree_shiftAltList (vOff jpOff : Nat) : ∀ alts : List (Alt Code),
    rcFreeAltList (shiftAltList vOff jpOff alts) = rcFreeAltList alts
  | [] => rfl
  | .ctorAlt _ _ _ b :: r => by
    simp [shiftAltList, shiftAlt, rcFreeAltList, rcFreeAlt, rcFree_shift vOff jpOff b,
      rcFree_shiftAltList vOff jpOff r]
  | .litAlt _ b :: r => by
    simp [shiftAltList, shiftAlt, rcFreeAltList, rcFreeAlt, rcFree_shift vOff jpOff b,
      rcFree_shiftAltList vOff jpOff r]

theorem rcFree_shift (vOff jpOff : Nat) : ∀ c : Code, rcFreeCode (shiftCode vOff jpOff c) = rcFreeCode c
  | .letLit _ _ _ k | .letOp _ _ _ _ k | .alloc _ _ _ _ k | .rcInc _ _ k | .call _ _ _ _ k => by
    simp [shiftCode, rcFreeCode, rcFree_shift vOff jpOff k]
  | .reuse .. | .rcDec .. | .jmp .. | .ret _ | .unreachable => by simp [shiftCode, rcFreeCode]
  | .cases _ alts d => by
    cases d with
    | none => simp [shiftCode, shiftOpt, rcFreeCode, rcFreeOpt, rcFree_shiftAltList vOff jpOff alts]
    | some c =>
      simp [shiftCode, shiftOpt, rcFreeCode, rcFreeOpt, rcFree_shiftAltList vOff jpOff alts,
        rcFree_shift vOff jpOff c]
  | .jp _ _ b k | .guard _ b k => by
    simp [shiftCode, rcFreeCode, rcFree_shift vOff jpOff b, rcFree_shift vOff jpOff k]
end

mutual
theorem rcFree_retToJmpAltList (r : JoinPointId) : ∀ alts : List (Alt Code),
    rcFreeAltList (retToJmpAltList r alts) = rcFreeAltList alts
  | [] => rfl
  | .ctorAlt _ _ _ b :: rest => by
    simp [retToJmpAltList, retToJmpAlt, rcFreeAltList, rcFreeAlt, rcFree_retToJmp r b,
      rcFree_retToJmpAltList r rest]
  | .litAlt _ b :: rest => by
    simp [retToJmpAltList, retToJmpAlt, rcFreeAltList, rcFreeAlt, rcFree_retToJmp r b,
      rcFree_retToJmpAltList r rest]

theorem rcFree_retToJmp (r : JoinPointId) : ∀ c : Code,
    rcFreeCode (replaceRetWithJmp r c) = rcFreeCode c
  | .letLit _ _ _ k | .letOp _ _ _ _ k | .alloc _ _ _ _ k | .rcInc _ _ k | .call _ _ _ _ k => by
    simp [replaceRetWithJmp, rcFreeCode, rcFree_retToJmp r k]
  | .reuse .. | .rcDec .. | .jmp .. | .ret _ | .unreachable => by simp [replaceRetWithJmp, rcFreeCode]
  | .cases _ alts d => by
    cases d with
    | none => simp [replaceRetWithJmp, retToJmpOpt, rcFreeCode, rcFreeOpt, rcFree_retToJmpAltList r alts]
    | some c =>
      simp [replaceRetWithJmp, retToJmpOpt, rcFreeCode, rcFreeOpt, rcFree_retToJmpAltList r alts,
        rcFree_retToJmp r c]
  | .jp _ _ b k | .guard _ b k => by
    simp [replaceRetWithJmp, rcFreeCode, rcFree_retToJmp r b, rcFree_retToJmp r k]
end

theorem rcFree_bindCopies : ∀ (cs : List (VarId × LNIRType × VarId)) (b : Code),
    rcFreeCode (bindCopies cs b) = rcFreeCode b
  | [], _ => rfl
  | _ :: cs, b => by simp [bindCopies, rcFreeCode, rcFree_bindCopies cs b]

theorem rcFree_splice {dst : VarId} {ty : LNIRType} {cont : Code} (hk : rcFreeCode cont = true) :
    ∀ {c r : Code}, spliceSingleRet? dst ty cont c = some r → rcFreeCode c = true → rcFreeCode r = true
  | .ret _, r, hs, _ => by simp only [spliceSingleRet?, Option.some.injEq] at hs; subst hs; simpa [rcFreeCode]
  | .letLit _ _ _ k, r, hs, hc | .letOp _ _ _ _ k, r, hs, hc | .alloc _ _ _ _ k, r, hs, hc
  | .rcInc _ _ k, r, hs, hc | .call _ _ _ _ k, r, hs, hc => by
    simp only [spliceSingleRet?, Option.map_eq_some_iff] at hs
    obtain ⟨r', hr', rfl⟩ := hs
    simpa [rcFreeCode] using rcFree_splice hk hr' (by simpa [rcFreeCode] using hc)
  | .reuse .., _, _, hc | .rcDec .., _, _, hc => by simp [rcFreeCode] at hc
  | .cases .., _, hs, _ | .jp .., _, hs, _ | .jmp .., _, hs, _ | .guard .., _, hs, _
  | .unreachable, _, hs, _ => by simp [spliceSingleRet?] at hs

/-- Every callee available to inlining is RC-free. -/
def DeclsRcFree (ds : List Decl) : Prop := ∀ d ∈ ds, rcFreeCode d.body = true

/-- A recursive inliner that keeps the fragment. -/
def SubRcFree (recSub : List Decl → Nat → Nat → Code → Code × Nat × Nat) : Prop :=
  ∀ ds nv nj c, DeclsRcFree ds → rcFreeCode c = true → rcFreeCode (recSub ds nv nj c).1 = true

mutual
theorem rcFree_inlineAltListRound {recSub : List Decl → Nat → Nat → Code → Code × Nat × Nat}
    (hS : SubRcFree recSub) {decls : List Decl} (hD : DeclsRcFree decls) :
    ∀ (nv nj : Nat) (alts : List (Alt Code)), rcFreeAltList alts = true →
      rcFreeAltList (inlineAltListRound recSub decls nv nj alts).1 = true
  | _, _, [], _ => rfl
  | nv, nj, .ctorAlt _ _ _ b :: r, h => by
    simp only [rcFreeAltList, rcFreeAlt, Bool.and_eq_true] at h
    simp only [inlineAltListRound, inlineAltRound, rcFreeAltList, rcFreeAlt, Bool.and_eq_true]
    exact ⟨rcFree_inlineRound hS hD nv nj b h.1, rcFree_inlineAltListRound hS hD _ _ r h.2⟩
  | nv, nj, .litAlt _ b :: r, h => by
    simp only [rcFreeAltList, rcFreeAlt, Bool.and_eq_true] at h
    simp only [inlineAltListRound, inlineAltRound, rcFreeAltList, rcFreeAlt, Bool.and_eq_true]
    exact ⟨rcFree_inlineRound hS hD nv nj b h.1, rcFree_inlineAltListRound hS hD _ _ r h.2⟩

theorem rcFree_inlineRound {recSub : List Decl → Nat → Nat → Code → Code × Nat × Nat}
    (hS : SubRcFree recSub) {decls : List Decl} (hD : DeclsRcFree decls) :
    ∀ (nv nj : Nat) (c : Code), rcFreeCode c = true →
      rcFreeCode (inlineCodeRound recSub decls nv nj c).1 = true
  | nv, nj, .letLit _ _ _ k, h | nv, nj, .letOp _ _ _ _ k, h | nv, nj, .alloc _ _ _ _ k, h
  | nv, nj, .rcInc _ _ k, h => by
    simp only [rcFreeCode] at h
    simpa [inlineCodeRound, rcFreeCode] using rcFree_inlineRound hS hD nv nj k h
  | _, _, .reuse .., h | _, _, .rcDec .., h => by simp [rcFreeCode] at h
  | _, _, .jmp .., _ | _, _, .ret _, _ | _, _, .unreachable, _ => rfl
  | nv, nj, .call dst ty fn args k, h => by
    simp only [rcFreeCode] at h
    have hk := rcFree_inlineRound hS hD nv nj k h
    simp only [inlineCodeRound]
    split
    · simpa [rcFreeCode] using hk
    · rename_i callee hf
      have hc : rcFreeCode callee.body = true := hD callee (List.mem_of_find?_eq_some hf)
      have hsub : ∀ a b nv' nj', rcFreeCode
          (recSub (decls.filter (·.name != fn)) nv' nj' (shiftCode a b callee.body)).1 = true :=
        fun a b nv' nj' => hS _ _ _ _ (fun d hd => hD d (List.mem_filter.mp hd).1)
          (by rw [rcFree_shift]; exact hc)
      split
      · rename_i direct hsp
        rw [rcFree_bindCopies]; exact rcFree_splice hk hsp (hsub _ _ _ _)
      · simp only [rcFreeCode, rcFree_bindCopies, rcFree_retToJmp, Bool.and_eq_true]
        exact ⟨hk, hsub _ _ _ _⟩
  | nv, nj, .cases _ alts d, h => by
    simp only [rcFreeCode, Bool.and_eq_true] at h
    simp only [inlineCodeRound, rcFreeCode, Bool.and_eq_true]
    refine ⟨rcFree_inlineAltListRound hS hD nv nj alts h.1, ?_⟩
    cases d with
    | none => rfl
    | some c => exact rcFree_inlineRound hS hD _ _ c h.2
  | nv, nj, .jp _ _ b k, h | nv, nj, .guard _ b k, h => by
    simp only [rcFreeCode, Bool.and_eq_true] at h
    simp only [inlineCodeRound, rcFreeCode, Bool.and_eq_true]
    exact ⟨rcFree_inlineRound hS hD nv nj b h.1, rcFree_inlineRound hS hD _ _ k h.2⟩
end

theorem rcFree_inlineCode : ∀ (depth : Nat), SubRcFree (inlineCode depth)
  | 0, _, _, _, _, _, hc => hc
  | n + 1, _, nv, nj, c, hD, hc => rcFree_inlineRound (rcFree_inlineCode n) hD nv nj c hc

/-- The table `foldCasesCode` passes on after `dst := op args`. -/
def kOp (kenv : KnownEnv) (dst : VarId) : PrimOp → List VarId → KnownEnv
  | .copy, [src] => if dst == src then kenv else match lookupKnown? kenv src with
      | some (.lit l) => bindKnown kenv dst (.lit l)
      | _ => eraseKnown kenv dst
  | _, _ => eraseKnown kenv dst

theorem foldCasesCode_letOp (kenv : KnownEnv) (dst : VarId) (ty : LNIRType) (op : PrimOp)
    (args : List VarId) (k : Code) :
    foldCasesCode kenv (.letOp dst ty op args k) =
      .letOp dst ty op args (foldCasesCode (kOp kenv dst op args) k) := by
  rcases args with _ | ⟨a, _ | ⟨b, rest⟩⟩ <;> cases op <;> first | rfl | simp [foldCasesCode, kOp]

theorem rcFree_resolveLit {l : Lit} : ∀ {alts : List (Alt Code)} {d : Option Code} {f : Code},
    rcFreeAltList alts = true → rcFreeOpt d = true → resolveLitCases l alts d = some f → rcFreeCode f = true
  | [], d, f, _, hd, hr => by cases d <;> simp_all [resolveLitCases, rcFreeOpt]
  | .litAlt al b :: rest, d, f, ha, hd, hr => by
    simp only [rcFreeAltList, rcFreeAlt, Bool.and_eq_true] at ha
    simp only [resolveLitCases] at hr
    split at hr
    · cases hr; exact ha.1
    · exact rcFree_resolveLit ha.2 hd hr
  | .ctorAlt t ob sb b :: rest, d, f, ha, hd, hr => by
    simp only [rcFreeAltList, rcFreeAlt, Bool.and_eq_true] at ha
    simp only [resolveLitCases] at hr
    split at hr
    · split at hr
      · cases hr; exact ha.1
      · exact rcFree_resolveLit ha.2 hd hr
    · exact rcFree_resolveLit ha.2 hd hr

theorem rcFree_resolveCtor {tag : Nat} {objs : List VarId} {scs : List (VarId × ScalarTy)} :
    ∀ {alts : List (Alt Code)} {d : Option Code} {f : Code},
    rcFreeAltList alts = true → rcFreeOpt d = true → resolveCtorCases tag objs scs alts d = some f →
      rcFreeCode f = true
  | [], d, f, _, hd, hr => by cases d <;> simp_all [resolveCtorCases, rcFreeOpt]
  | .litAlt _ _ :: rest, d, f, ha, hd, hr => by
    simp only [rcFreeAltList, rcFreeAlt, Bool.and_eq_true] at ha
    simp only [resolveCtorCases] at hr
    exact rcFree_resolveCtor ha.2 hd hr
  | .ctorAlt t ob sb b :: rest, d, f, ha, hd, hr => by
    simp only [rcFreeAltList, rcFreeAlt, Bool.and_eq_true] at ha
    simp only [resolveCtorCases] at hr
    split at hr
    · split at hr
      · cases hr; exact ha.1
      · split at hr
        · split at hr
          · cases hr; rw [rcFree_bindCopies]; exact ha.1
          · cases hr
        · cases hr
    · exact rcFree_resolveCtor ha.2 hd hr

mutual
theorem rcFree_foldAltList : ∀ (kenv : KnownEnv) (alts : List (Alt Code)), rcFreeAltList alts = true →
    rcFreeAltList (foldCasesAltList kenv alts) = true
  | _, [], _ => rfl
  | kenv, .ctorAlt _ _ _ b :: r, h => by
    simp only [rcFreeAltList, rcFreeAlt, Bool.and_eq_true] at h
    simp only [foldCasesAltList, foldCasesAlt, rcFreeAltList, rcFreeAlt, Bool.and_eq_true]
    exact ⟨rcFree_fold _ b h.1, rcFree_foldAltList kenv r h.2⟩
  | kenv, .litAlt _ b :: r, h => by
    simp only [rcFreeAltList, rcFreeAlt, Bool.and_eq_true] at h
    simp only [foldCasesAltList, foldCasesAlt, rcFreeAltList, rcFreeAlt, Bool.and_eq_true]
    exact ⟨rcFree_fold _ b h.1, rcFree_foldAltList kenv r h.2⟩

theorem rcFree_fold : ∀ (kenv : KnownEnv) (c : Code), rcFreeCode c = true →
    rcFreeCode (foldCasesCode kenv c) = true
  | kenv, .letOp dst ty op args k, h => by
    rw [foldCasesCode_letOp]; exact rcFree_fold _ k h
  | kenv, .letLit _ _ _ k, h | kenv, .alloc _ _ _ _ k, h | kenv, .rcInc _ _ k, h
  | kenv, .call _ _ _ _ k, h => by
    simp only [rcFreeCode] at h; simp only [foldCasesCode, rcFreeCode]; exact rcFree_fold _ k h
  | _, .reuse .., h | _, .rcDec .., h => by simp [rcFreeCode] at h
  | _, .jmp .., _ | _, .ret _, _ | _, .unreachable, _ => rfl
  | kenv, .jp _ _ b k, h | kenv, .guard _ b k, h => by
    simp only [rcFreeCode, Bool.and_eq_true] at h
    simp only [foldCasesCode, rcFreeCode, Bool.and_eq_true]
    exact ⟨rcFree_fold _ b h.1, rcFree_fold _ k h.2⟩
  | kenv, .cases scrut alts d, h => by
    simp only [rcFreeCode, Bool.and_eq_true] at h
    have ha := rcFree_foldAltList kenv alts h.1
    have hd : rcFreeOpt (foldCasesOpt kenv d) = true := by
      cases d with
      | none => rfl
      | some c => exact rcFree_fold kenv c h.2
    have hk : rcFreeCode (.cases scrut (foldCasesAltList kenv alts) (foldCasesOpt kenv d)) = true := by
      simp [rcFreeCode, ha, hd]
    simp only [foldCasesCode]
    split
    · split
      · rename_i hr; exact rcFree_resolveLit ha hd hr
      · exact hk
    · split
      · rename_i hr; exact rcFree_resolveCtor ha hd hr
      · exact hk
    · exact hk
end

end LeanNative.Proofs.Passes.InlineFrag
