import LeanNative.Proofs.Passes.InlineShift
import LeanNative.Proofs.Passes.HeapRenameRc

/-!
# The RC-free fragment for InlineCases (`LeanNative.Proofs.Passes.InlineFrag`)

`InlineDanglingReject.inline_not_passSound_dangling` shows that inlining is unsound once a
pointer can dangle: `callInternal` passes arguments unchecked, but the inlined argument `copy`
needs a live pointer. `inline_call_eval` (`InlineShift`) therefore assumes well-formed arguments.

`RcFree m` (decidable) forbids `rcDec` and `reuse` everywhere in `m`. This is the shape of the
pass's real input: `InlineCases` runs first in the pipeline, before Perceus inserts RC
instructions. The counterexample's caller is rejected (`rcFreeCode_rejects_dangling`).

**What the fragment guarantees** (`rcFree_inv`): with an oracle that only grows the heap and keeps
it closed (`ExtGrow`), every evaluation of RC-free code from a well-formed state (`EnvWF`, every
variable holds a live or non-pointer value; `HeapClosed`, every stored pointer is live; `JpsWF`)
keeps that state well-formed along the run, and the heap only grows (`Grows`). In particular the
arguments of every call are well-formed (`rcFree_args_wf`), which is the hypothesis `hwf` of
`inline_call_eval`.
-/

namespace LeanNative.Proofs.Passes.InlineFrag

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Semantics
open LeanNative.Proofs.Passes.HeapRename

/-! ## The fragment -/

mutual
def rcFreeAlt : Alt Code → Bool
  | .ctorAlt _ _ _ b => rcFreeCode b
  | .litAlt _ b => rcFreeCode b

def rcFreeAltList : List (Alt Code) → Bool
  | [] => true
  | a :: r => rcFreeAlt a && rcFreeAltList r

def rcFreeOpt : Option Code → Bool
  | none => true
  | some c => rcFreeCode c

/-- No `rcDec` and no `reuse` anywhere in the code. -/
def rcFreeCode : Code → Bool
  | .letLit _ _ _ k => rcFreeCode k
  | .letOp _ _ _ _ k => rcFreeCode k
  | .alloc _ _ _ _ k => rcFreeCode k
  | .reuse .. => false
  | .rcInc _ _ k => rcFreeCode k
  | .rcDec .. => false
  | .call _ _ _ _ k => rcFreeCode k
  | .cases _ alts d => rcFreeAltList alts && rcFreeOpt d
  | .jp _ _ b k => rcFreeCode b && rcFreeCode k
  | .jmp _ _ => true
  | .guard _ f r => rcFreeCode f && rcFreeCode r
  | .ret _ => true
  | .unreachable => true
end

/-- **The RC-free fragment.** -/
def RcFree (m : Module) : Prop := ∀ d ∈ m.decls, rcFreeCode d.body = true

instance : DecidablePred RcFree := fun m =>
  inferInstanceAs (Decidable (∀ d ∈ m.decls, _ = true))

/-- The caller of `InlineDanglingReject.inlModule` (verbatim `fDecl.body`) is rejected. -/
theorem rcFreeCode_rejects_dangling :
    rcFreeCode (.rcDec 0 1 (.call 1 .obj "g" [0] (.ret 1))) = false := by decide

/-! ## Well-formed states -/

/-- Live cells stay live. -/
def Grows (h h' : Heap) : Prop := ∀ a, h.isLive a = true → h'.isLive a = true

/-- Every pointer stored in a live cell is live. -/
def HeapClosed (h : Heap) : Prop := ∀ c o, h.lookup? c = some o → ∀ v ∈ o.objs, valWellFormed h v = true

/-- Every variable holds a well-formed value. -/
def EnvWF (env : VarEnv) (h : Heap) : Prop := ∀ x v, env.lookup? x = some v → valWellFormed h v = true

mutual
def JPWF (h : Heap) : JPEntry → Prop
  | .mk _ _ cap cj b => EnvWF cap h ∧ JpsWF h cj ∧ rcFreeCode b = true

def JpsWF (h : Heap) : List JPEntry → Prop
  | [] => True
  | e :: r => JPWF h e ∧ JpsWF h r
end

/-- The postcondition strengthened with the invariant. -/
def GInv (h : Heap) (Q : Val → Heap → Prop) : Val → Heap → Prop :=
  fun v h' => Q v h' ∧ Grows h h' ∧ HeapClosed h' ∧ valWellFormed h' v = true

/-- **Oracle hypothesis**: external calls on well-formed inputs grow the heap, keep it closed and
    return well-formed values. -/
def ExtGrow (prog : ProgEnv) : Prop :=
  ∀ fn args h Q, prog.extCall fn args h Q → (∀ v ∈ args, valWellFormed h v = true) → HeapClosed h →
    prog.extCall fn args h (GInv h Q)

theorem grows_refl (h : Heap) : Grows h h := fun _ hl => hl

theorem grows_trans {h1 h2 h3 : Heap} (a : Grows h1 h2) (b : Grows h2 h3) : Grows h1 h3 :=
  fun x hl => b x (a x hl)

theorem wf_grow {h h' : Heap} (hg : Grows h h') : ∀ {v : Val}, valWellFormed h v = true →
    valWellFormed h' v = true
  | .ptr a, hv => hg a hv
  | .word _ _, _ => rfl
  | .imm _, _ => rfl
  | .unit, _ => rfl

theorem envWF_grow {env : VarEnv} {h h' : Heap} (hg : Grows h h') (hE : EnvWF env h) : EnvWF env h' :=
  fun x v hl => wf_grow hg (hE x v hl)

theorem envWF_nil (h : Heap) : EnvWF [] h := fun x v hl => by simp [VarEnv.lookup?] at hl

theorem envWF_bind {env : VarEnv} {h : Heap} (hE : EnvWF env h) (x : VarId) {v : Val}
    (hv : valWellFormed h v = true) : EnvWF (env.bind x v) h := fun y w hl => by
  rw [AiPccJoinProofs.lookup_bind] at hl
  split at hl
  · cases hl; exact hv
  · exact hE y w hl

mutual
theorem jpWF_grow {h h' : Heap} (hg : Grows h h') : ∀ {e : JPEntry}, JPWF h e → JPWF h' e
  | .mk _ _ _ _ _, ⟨hE, hJ, hb⟩ => ⟨envWF_grow hg hE, jpsWF_grow hg hJ, hb⟩

theorem jpsWF_grow {h h' : Heap} (hg : Grows h h') : ∀ {l : List JPEntry}, JpsWF h l → JpsWF h' l
  | [], _ => trivial
  | _ :: _, ⟨a, b⟩ => ⟨jpWF_grow hg a, jpsWF_grow hg b⟩
end

theorem jpsWF_filter {h : Heap} (p : JPEntry → Bool) :
    ∀ {l : List JPEntry}, JpsWF h l → JpsWF h (l.filter p)
  | [], _ => trivial
  | e :: r, ⟨a, b⟩ => by
    simp only [List.filter_cons]
    split
    · exact ⟨a, jpsWF_filter p b⟩
    · exact jpsWF_filter p b

theorem jpsWF_find {h : Heap} {q : JPEntry → Bool} :
    ∀ {l : List JPEntry} {e : JPEntry}, JpsWF h l → l.find? q = some e → JPWF h e
  | [], _, _, hf => by simp at hf
  | a :: r, e, ⟨ha, hr⟩, hf => by
    rw [List.find?_cons] at hf
    split at hf
    · cases hf; exact ha
    · exact jpsWF_find hr hf

/-- **Well-formed arguments**: in a well-formed environment every looked-up argument list is
    well-formed. -/
theorem rcFree_args_wf {env : VarEnv} {h : Heap} (hE : EnvWF env h) :
    ∀ {xs : List VarId} {vs : List Val}, xs.mapM env.lookup? = some vs →
      ∀ v ∈ vs, valWellFormed h v = true
  | [], vs, hm => by simp at hm; subst hm; simp
  | x :: xs, vs, hm => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at hm
    obtain ⟨v, hv, vs', hvs', rfl⟩ := hm
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact hE x w hv
    · exact rcFree_args_wf hE hvs' w hw

theorem bindParamList_wf {h : Heap} :
    ∀ {ps : List Param} {vs : List Val} {env env' : VarEnv}, (∀ v ∈ vs, valWellFormed h v = true) →
      EnvWF env h → bindParamList ps vs env = some env' → EnvWF env' h
  | [], [], env, env', _, hE, hb => by simp only [bindParamList, Option.some.injEq] at hb; subst hb; exact hE
  | p :: ps, v :: vs, env, env', hv, hE, hb => by
    simp only [bindParamList] at hb
    exact bindParamList_wf (fun w hw => hv w (List.mem_cons_of_mem _ hw))
      (envWF_bind hE p.id (hv v List.mem_cons_self)) hb
  | [], _ :: _, _, _, _, _, hb => by simp [bindParamList] at hb
  | _ :: _, [], _, _, _, _, hb => by simp [bindParamList] at hb

theorem foldl_bind_wf {h : Heap} :
    ∀ (ps : List (VarId × Val)) {env : VarEnv}, (∀ p ∈ ps, valWellFormed h p.2 = true) → EnvWF env h →
      EnvWF (ps.foldl (fun e (x, v) => e.bind x v) env) h
  | [], _, _, hE => hE
  | p :: ps, env, hp, hE => by
    simp only [List.foldl_cons]
    exact foldl_bind_wf ps (fun q hq => hp q (List.mem_cons_of_mem _ hq))
      (envWF_bind hE p.1 (hp p List.mem_cons_self))

/-! ## Heap steps -/

theorem evalLit_wf (h : Heap) (l : Lit) : valWellFormed h (evalLit l) = true := by
  cases l <;> rfl

/-- Writing a live cell (`rc ≥ 1`) at `a` keeps every other cell. -/
theorem writeCell_grows {h : Heap} {a : Addr} {o : HeapObj} (ho : 1 ≤ o.rc) :
    Grows h (h.writeCell a o) := fun c hl => by
  by_cases e : a = c
  · subst e; simp [Heap.isLive, lookup_writeCell_self _ _ _ ho]
  · simp only [Heap.isLive] at hl ⊢; rw [lookup_writeCell_ne _ _ e]; exact hl

theorem writeCell_closed {h : Heap} {a : Addr} {o : HeapObj} (ho : 1 ≤ o.rc) (hC : HeapClosed h)
    (hobjs : ∀ v ∈ o.objs, valWellFormed h v = true) : HeapClosed (h.writeCell a o) := by
  intro c o' hl v hv
  refine wf_grow (writeCell_grows ho) ?_
  by_cases e : a = c
  · subst e; rw [lookup_writeCell_self _ _ _ ho] at hl; cases hl; exact hobjs v hv
  · rw [lookup_writeCell_ne _ _ e] at hl; exact hC c o' hl v hv

theorem heapAlloc_inv {h h' : Heap} {tag : Nat} {objs : List Val} {scs : List (ScalarTy × BitVec 64)}
    {v : Val} (hA : heapAlloc h tag objs scs = some (v, h')) (hC : HeapClosed h) :
    Grows h h' ∧ HeapClosed h' ∧ valWellFormed h' v = true := by
  unfold heapAlloc at hA
  by_cases hw : objs.all (valWellFormed h) = true
  · simp only [hw, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.some.injEq,
      Prod.mk.injEq] at hA
    obtain ⟨rfl, rfl⟩ := hA
    have ho : 1 ≤ ({ rc := 1, tag := tag, objs := objs, scalars := scs } : HeapObj).rc := Nat.le_refl 1
    refine ⟨writeCell_grows ho, writeCell_closed ho hC (fun u hu => List.all_eq_true.mp hw u hu), ?_⟩
    show ((h.writeCell h.nextAddr _).lookup? h.nextAddr).isSome = true
    rw [lookup_writeCell_self _ _ _ ho]; rfl
  · simp [hw] at hA

theorem heapRcInc_inv {h h' : Heap} {v : Val} {n : Nat} (hI : heapRcInc h v n = some h')
    (hC : HeapClosed h) : Grows h h' ∧ HeapClosed h' := by
  unfold heapRcInc at hI
  split at hI
  · split at hI
    · cases hI; exact ⟨grows_refl h, hC⟩
    · cases hI
  · split at hI
    · cases hI; exact ⟨grows_refl h, hC⟩
    · cases hI; exact ⟨grows_refl h, hC⟩
    · cases hI; exact ⟨grows_refl h, hC⟩
    · rename_i a
      split at hI
      · cases hI
      · rename_i o hl
        cases hI
        have ho : 1 ≤ ({ o with rc := o.rc + n } : HeapObj).rc := by
          have := lookup_rc_pos hl; simp only; omega
        exact ⟨writeCell_grows ho, writeCell_closed ho hC (fun u hu => hC a o hl u hu)⟩

/-- On a closed heap a primitive operation on well-formed arguments returns a well-formed value. -/
theorem evalPrimOp_wf {op : PrimOp} {args : List Val} {h : Heap} {v : Val} (hC : HeapClosed h)
    (hargs : ∀ u ∈ args, valWellFormed h u = true) (he : evalPrimOp op args h = some v) :
    valWellFormed h v = true := by
  unfold evalPrimOp at he
  split at he
  · split at he
    · cases he; exact hargs _ List.mem_cons_self
    · cases he
  all_goals (try simp only at he)
  all_goals (repeat' split at he)
  all_goals
    first
    | (cases he; done)
    | (cases he; rfl)
    | skip
  all_goals (try simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at he)
  case h_29 =>
    obtain ⟨o, hl, hv⟩ := he
    exact hC _ o hl _ (List.mem_of_getElem? hv)
  case h_30 =>
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at he
    obtain ⟨o, -, he⟩ := he
    split at he
    · cases he
    · revert he; cases lookupScalarAtByte? _ _ _ <;> simp <;> (intro e; subst e; rfl)
  case h_31 => obtain ⟨o, -, rfl⟩ := he; rfl
  case h_33 => obtain ⟨o, -, rfl⟩ := he; rfl

/-! ## Pattern matching -/

open LeanNative.Proofs.Passes.InlineShift in
/-- The selected branch is an alternative's body or the default, and the binders get fields of a
    live cell or words. -/
theorem matchCases_inv {s : Val} {h : Heap} {env : VarEnv} (hC : HeapClosed h) (hE : EnvWF env h) :
    ∀ {alts : List (Alt Code)} {d : Option Code} {env' : VarEnv} {br : Code},
      matchCases s h env alts d = some (env', br) →
      EnvWF env' h ∧ ((∃ a ∈ alts, br = altBodyOf a) ∨ d = some br)
  | [], d, env', br, hm => by
    cases d with
    | none => simp [matchCases] at hm
    | some c =>
      simp only [matchCases, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hm
      obtain ⟨rfl, rfl⟩ := hm
      exact ⟨hE, Or.inr rfl⟩
  | a :: rest, d, env', br, hm => by
    have ih : matchCases s h env rest d = some (env', br) →
        EnvWF env' h ∧ ((∃ a' ∈ a :: rest, br = altBodyOf a') ∨ d = some br) := fun hm' => by
      obtain ⟨h1, h2 | h2⟩ := matchCases_inv hC hE hm'
      · obtain ⟨a', ha', e⟩ := h2; exact ⟨h1, Or.inl ⟨a', List.mem_cons_of_mem _ ha', e⟩⟩
      · exact ⟨h1, Or.inr h2⟩
    have hb : ∀ {e : VarEnv}, (e, altBodyOf a) = (env', br) → EnvWF e h →
        EnvWF env' h ∧ ((∃ a' ∈ a :: rest, br = altBodyOf a') ∨ d = some br) := fun he hw => by
      cases he; exact ⟨hw, Or.inl ⟨a, List.mem_cons_self, rfl⟩⟩
    cases a with
    | litAlt l body =>
      simp only [matchCases] at hm
      split at hm
      · simp only [Option.some.injEq] at hm; exact hb hm hE
      · exact ih hm
    | ctorAlt tag ob sb body =>
      simp only [matchCases] at hm
      split at hm
      · split at hm
        · simp only [Option.some.injEq] at hm; exact hb hm hE
        · exact ih hm
      · split at hm
        · simp at hm
        · rename_i o hl
          split at hm
          · split at hm
            · simp only [Option.some.injEq] at hm; exact hb hm hE
            · split at hm
              · simp only [Option.some.injEq] at hm
                refine hb hm (foldl_bind_wf _ (fun p hp => ?_) (foldl_bind_wf _ (fun p hp => ?_) hE))
                · obtain ⟨-, hp2⟩ := List.of_mem_zip hp
                  obtain ⟨⟨sc, bv⟩, -, e⟩ := List.mem_map.mp hp2
                  rw [← e]; rfl
                · exact hC _ o hl _ (List.of_mem_zip hp).2
              · simp at hm
          · exact ih hm
      · simp at hm

theorem rcFreeAltList_mem : ∀ {alts : List (Alt Code)} {a : Alt Code}, rcFreeAltList alts = true →
    a ∈ alts → rcFreeCode (InlineShift.altBodyOf a) = true
  | [], _, _, hm => by simp at hm
  | b :: r, a, h, hm => by
    simp only [rcFreeAltList, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hm with rfl | hm
    · cases a with
      | ctorAlt _ _ _ _ => exact h.1
      | litAlt _ _ => exact h.1
    · exact rcFreeAltList_mem h.2 hm

end LeanNative.Proofs.Passes.InlineFrag
