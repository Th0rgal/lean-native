import LeanNative.Proofs.Passes.InlineShiftEnv

/-!
# The inlining lemma: shifted, ret-redirected callee bodies (`LeanNative.Proofs.Passes.InlineShift`)

The hardest lemma of the InlineCases plan, tested first. `InlineCases` replaces a call by the
callee body `c` renamed with `shiftCode vOff jpOff` (variables `+ vOff`, join points `+ jpOff`)
and, for multi-branch callees, with every `ret r` redirected to `jmp retJp [r]`
(`replaceRetWithJmp`). This file proves that this code simulates the callee's own evaluation
(`OmniEval.callInternal`: fresh environment, no join points):

* `EnvSub vOff envC env'`: every variable bound in the callee's environment is bound, to the same
  value, at its shifted name;
* `SJps T jpsC pre`: the optimized join points are a shifted copy `pre` of the callee's, in front
  of a fixed tail `T` (the caller's join points and the return join point `retJp`);
* **`inline_body_eval`**: if `c` evaluates from `(envC, jpsC)` to outcomes `Qc`, and every
  outcome resumes correctly at `retJp`, then `replaceRetWithJmp retJp (shiftCode vOff jpOff c)`
  evaluates from any related state, with the caller's postcondition. The only freshness needed
  is `c.maxJp + jpOff < retJp` and that the tail's ids are below `jpOff` or equal to `retJp`.
* **`inline_call_eval`**: the whole call site `jp retJp [dst] k (copies; body')`, assuming the
  arguments are well-formed. `InlineDanglingReject` shows that assumption cannot be dropped.
-/

namespace LeanNative.Proofs.Passes.InlineShift

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Semantics
open LeanNative.Transform.InlineCases
open LeanNative.Proofs.Passes.AiPccJoinProofs (lookup_bind mapM_cons_some)

/-! ## Shifted join points -/

mutual
/-- An optimized join point is the shifted, ret-redirected copy of a callee join point, whose
    captured join points are a shifted copy in front of the tail `T`. -/
def SJPRel (vOff jpOff retJp : Nat) (T : List JPEntry) : JPEntry → JPEntry → Prop
  | .mk i ps capC cjC b, .mk i' ps' capO cjO b' =>
    i' = i + jpOff ∧ ps' = shiftPs vOff ps ∧ b' = tr vOff jpOff retJp b ∧ i + jpOff < retJp ∧
      b.maxJp + jpOff < retJp ∧ EnvSub vOff capC capO ∧
      ∃ pre, cjO = pre ++ T ∧ SJps vOff jpOff retJp T cjC pre

/-- Pointwise `SJPRel`. -/
def SJps (vOff jpOff retJp : Nat) (T : List JPEntry) : List JPEntry → List JPEntry → Prop
  | [], [] => True
  | a :: r, b :: s => SJPRel vOff jpOff retJp T a b ∧ SJps vOff jpOff retJp T r s
  | _, _ => False
end

section JP
variable {vOff jpOff retJp : Nat} {T : List JPEntry}

theorem sjpRel_id : ∀ {a b : JPEntry}, SJPRel vOff jpOff retJp T a b →
    b.id = a.id + jpOff ∧ a.id + jpOff < retJp
  | .mk _ _ _ _ _, .mk _ _ _ _ _, h => by
    simp only [SJPRel] at h
    exact ⟨h.1, h.2.2.2.1⟩

theorem sjps_find (id : JoinPointId) :
    ∀ {l pre : List JPEntry} {e : JPEntry}, SJps vOff jpOff retJp T l pre →
      l.find? (fun e => e.id == id) = some e →
      ∃ e', pre.find? (fun e => e.id == id + jpOff) = some e' ∧ SJPRel vOff jpOff retJp T e e'
  | [], _, _, _, hf => by simp at hf
  | a :: r, b :: s, e, hS, hf => by
    have hid := (sjpRel_id hS.1).1
    rw [List.find?_cons] at hf
    rw [List.find?_cons, hid]
    by_cases ha : a.id = id
    · simp only [ha, beq_self_eq_true] at hf ⊢
      cases hf; exact ⟨b, rfl, hS.1⟩
    · have ha' : (a.id == id) = false := by simpa using ha
      have hb' : (a.id + jpOff == id + jpOff) = false := by
        simpa using fun e : a.id + jpOff = id + jpOff => ha (Nat.add_right_cancel e)
      simp only [ha', hb'] at hf ⊢
      exact sjps_find id hS.2 hf
  | _ :: _, [], _, hS, _ => hS.elim

theorem sjps_find_none :
    ∀ {l pre : List JPEntry}, SJps vOff jpOff retJp T l pre →
      pre.find? (fun e => e.id == retJp) = none
  | [], [], _ => rfl
  | a :: r, b :: s, hS => by
    obtain ⟨hid, hlt⟩ := sjpRel_id hS.1
    have : (b.id == retJp) = false := by
      have h2 : b.id < retJp := hid ▸ hlt
      simpa using Nat.ne_of_lt h2
    rw [List.find?_cons, this]
    exact sjps_find_none hS.2
  | [], _ :: _, hS => hS.elim
  | _ :: _, [], hS => hS.elim

theorem sjps_filter (id : JoinPointId) :
    ∀ {l pre : List JPEntry}, SJps vOff jpOff retJp T l pre →
      SJps vOff jpOff retJp T (l.filter (fun e => e.id != id))
        (pre.filter (fun e => e.id != id + jpOff))
  | [], [], _ => trivial
  | a :: r, b :: s, hS => by
    have hid := (sjpRel_id hS.1).1
    have hiff : (b.id != id + jpOff) = (a.id != id) := by
      rw [hid]
      by_cases ha : a.id = id
      · rw [ha]; simp
      · have : a.id + jpOff ≠ id + jpOff := fun e => ha (Nat.add_right_cancel e)
        have h1 : (a.id + jpOff != id + jpOff) = true := by simpa using this
        have h2 : (a.id != id) = true := by simpa using ha
        rw [h1, h2]
    simp only [List.filter_cons, hiff]
    split
    · exact ⟨hS.1, sjps_filter id hS.2⟩
    · exact sjps_filter id hS.2
  | [], _ :: _, hS => hS.elim
  | _ :: _, [], hS => hS.elim

theorem tail_filter (hT : ∀ e ∈ T, e.id < jpOff ∨ e.id = retJp) {i : Nat} (hi : i + jpOff < retJp) :
    T.filter (fun e => e.id != i + jpOff) = T := by
  apply List.filter_eq_self.mpr
  intro e he
  have := hT e he
  simp only [bne_iff_ne, ne_eq]
  intro he2
  rw [he2] at this
  rcases this with h | h
  · exact absurd h (Nat.not_lt.mpr (Nat.le_add_left _ _))
  · rw [h] at hi; exact absurd hi (Nat.lt_irrefl _)

end JP

/-! ## The inlining lemma -/

theorem le_max_add_lt {a b c d : Nat} (h : max a b + c < d) : a + c < d ∧ b + c < d :=
  ⟨Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.le_max_left _ _) _) h,
    Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.le_max_right _ _) _) h⟩

theorem optMaxJp_eq (d : Option Code) :
    optMaxJp d = (match d with | some c => c.maxJp | none => 0) := by cases d <;> rfl

/-- **The inlining lemma.** A callee evaluation is simulated by its shifted, ret-redirected body,
    resuming at the return join point `retJp`. -/
theorem inline_body_eval {vOff jpOff retJp : Nat} {prog : ProgEnv} {T : List JPEntry} {rp : Param}
    {capE : VarEnv} {capJ : List JPEntry} {kO : Code} {Q : Val → Heap → Prop}
    (hRet : T.find? (fun e => e.id == retJp) = some (.mk retJp [rp] capE capJ kO))
    (hT : ∀ e ∈ T, e.id < jpOff ∨ e.id = retJp)
    {envC : VarEnv} {jpsC : JPEnv} {h : Heap} {c : Code} {Qc : Val → Heap → Prop}
    (hEv : OmniEval prog envC jpsC h c Qc) :
    ∀ {env' : VarEnv} {pre : List JPEntry}, EnvSub vOff envC env' →
      SJps vOff jpOff retJp T jpsC pre → c.maxJp + jpOff < retJp →
      (∀ v h', Qc v h' → OmniEval prog (capE.bind rp.id v)
        (.mk retJp [rp] capE capJ kO :: capJ.filter (fun e => e.id != retJp)) h' kO Q) →
      OmniEval prog env' (pre ++ T) h (tr vOff jpOff retJp c) Q := by
  induction hEv with
  | @ret env jps h x v Q' hl hw hq =>
    intro env' pre hE hJ _ hK
    simp only [tr, shiftCode, replaceRetWithJmp]
    refine .jmp (argVals := [v]) (by simp [List.mapM_cons, hE x v hl]) ?_ (by simp [bindParamList])
      (hK v h hq)
    rw [List.find?_append, sjps_find_none hJ, hRet]; rfl
  | @letLit env jps h dst ty lit k Q' _ ih =>
    intro env' pre hE hJ hB hK
    simp only [tr, shiftCode, replaceRetWithJmp] at ih ⊢
    exact .letLit (ih (envSub_bind hE dst _) hJ (by simpa [Code.maxJp] using hB) hK)
  | @letOp env jps h dst ty op args argVals v k Q' hm he _ ih =>
    intro env' pre hE hJ hB hK
    simp only [tr, shiftCode, replaceRetWithJmp] at ih ⊢
    exact .letOp (mapM_sub hE hm) he (ih (envSub_bind hE dst _) hJ (by simpa [Code.maxJp] using hB) hK)
  | @alloc env jps h h' dst tag objs scalars objVals scPairs v k Q' hm hs ha _ ih =>
    intro env' pre hE hJ hB hK
    simp only [tr, shiftCode, replaceRetWithJmp] at ih ⊢
    exact .alloc (mapM_sub hE hm) (scalars_sub hE hs) ha
      (ih (envSub_bind hE dst _) hJ (by simpa [Code.maxJp] using hB) hK)
  | @reuse env jps h h' dst slot slotVal tag objs scalars objVals scPairs v k Q' hsl hm hs ha _ ih =>
    intro env' pre hE hJ hB hK
    simp only [tr, shiftCode, replaceRetWithJmp] at ih ⊢
    exact .reuse (hE slot slotVal hsl) (mapM_sub hE hm) (scalars_sub hE hs) ha
      (ih (envSub_bind hE dst _) hJ (by simpa [Code.maxJp] using hB) hK)
  | @rcInc env jps h h' src v n k Q' hl hi _ ih =>
    intro env' pre hE hJ hB hK
    simp only [tr, shiftCode, replaceRetWithJmp] at ih ⊢
    exact .rcInc (hE src v hl) hi (ih hE hJ (by simpa [Code.maxJp] using hB) hK)
  | @rcDec env jps h h' src v n k Q' hl hi _ ih =>
    intro env' pre hE hJ hB hK
    simp only [tr, shiftCode, replaceRetWithJmp] at ih ⊢
    exact .rcDec (hE src v hl) hi (ih hE hJ (by simpa [Code.maxJp] using hB) hK)
  | @callInternal env jps h dst ty fn args argVals d calleeEnv k Q' Qmid hm hf hb hbody _ _ ihk =>
    intro env' pre hE hJ hB hK
    simp only [tr, shiftCode, replaceRetWithJmp] at ihk ⊢
    exact .callInternal (mapM_sub hE hm) hf hb hbody (fun v hMid hq =>
      ihk v hMid hq (envSub_bind hE dst v) hJ (by simpa [Code.maxJp] using hB) hK)
  | @callExtern env jps h dst ty fn args argVals k Q' Qmid hm hf hx _ ihk =>
    intro env' pre hE hJ hB hK
    simp only [tr, shiftCode, replaceRetWithJmp] at ihk ⊢
    exact .callExtern (mapM_sub hE hm) hf hx (fun v hMid hq =>
      ihk v hMid hq (envSub_bind hE dst v) hJ (by simpa [Code.maxJp] using hB) hK)
  | @cases env jps h scrut scrutVal alts default? env2 branch Q' hl hmc _ ih =>
    intro env' pre hE hJ hB hK
    obtain ⟨env'', hmc', hE'⟩ := matchCases_sub (jpOff := jpOff) (retJp := retJp) hE hmc
    simp only [tr, shiftCode, replaceRetWithJmp]
    refine .cases (hE scrut scrutVal hl) hmc' (ih hE' hJ ?_ hK)
    have h1 := matchCases_maxJp hmc
    have hB' : max (Code.maxJpAltList alts) (optMaxJp default?) + jpOff < retJp := by
      rw [Code.maxJp.eq_def] at hB
      simp only at hB
      cases default? <;> exact hB
    exact Nat.lt_of_le_of_lt (Nat.add_le_add_right h1 _) hB'
  | @jp env jps h id params body k Q' _ ih =>
    intro env' pre hE hJ hB hK
    simp only [tr, shiftCode, replaceRetWithJmp] at ih ⊢
    simp only [Code.maxJp] at hB
    obtain ⟨hid, hB2⟩ := le_max_add_lt hB
    obtain ⟨hbody, hk⟩ := le_max_add_lt hB2
    refine .jp ?_
    rw [List.filter_append, tail_filter hT hid]
    exact ih hE (pre := JPEntry.mk (id + jpOff) (shiftPs vOff params) env' (pre ++ T)
        (tr vOff jpOff retJp body) :: pre.filter (fun e => e.id != id + jpOff))
      ⟨⟨rfl, rfl, rfl, hid, hbody, hE, pre, rfl, hJ⟩, sjps_filter id hJ⟩ hk hK
  | @jmp env jps h id args argVals params capEnv capJps body env2 Q' hm hf hb _ ih =>
    intro env' pre hE hJ hB hK
    simp only [tr, shiftCode, replaceRetWithJmp]
    obtain ⟨⟨i', ps', capO, cjO, bO⟩, hf', hrel⟩ := sjps_find id hJ hf
    simp only [SJPRel] at hrel
    obtain ⟨rfl, rfl, rfl, hid, hbody, hEc, pre', rfl, hJc⟩ := hrel
    obtain ⟨env'', hb', hE'⟩ := bindParamList_sub hEc hb
    refine .jmp (mapM_sub hE hm) (by rw [List.find?_append, hf']; rfl) hb' ?_
    have := ih hE' (pre := JPEntry.mk (id + jpOff) (shiftPs vOff params) capO (pre' ++ T)
        (tr vOff jpOff retJp body) :: pre'.filter (fun e => e.id != id + jpOff))
      ⟨⟨rfl, rfl, rfl, hid, hbody, hEc, pre', rfl, hJc⟩, sjps_filter id hJc⟩ hbody hK
    rw [List.filter_append, tail_filter hT hid]
    exact this
  | @guardTrue env jps h cond fast refFallback Q' hg _ ih =>
    intro env' pre hE hJ hB hK
    simp only [tr, shiftCode, replaceRetWithJmp] at ih ⊢
    simp only [Code.maxJp] at hB
    exact .guardTrue (evalGuard_sub hE cond hg) (ih hE hJ (le_max_add_lt hB).1 hK)
  | @guardFalse env jps h cond fast refFallback Q' hg _ ih =>
    intro env' pre hE hJ hB hK
    simp only [tr, shiftCode, replaceRetWithJmp] at ih ⊢
    simp only [Code.maxJp] at hB
    exact .guardFalse (evalGuard_sub hE cond hg) (ih hE hJ (le_max_add_lt hB).2 hK)

/-! ## The call site -/

/-- The argument copies `InlineCases` emits for `callee.params` and the call arguments. -/
def argCopies (vOff : Nat) (ps : List Param) (args : List VarId) : List (VarId × LNIRType × VarId) :=
  (ps.zip args).map fun (p, a) => (p.id + vOff, p.ty, a)

/-- The argument copies succeed on well-formed arguments and bind the shifted parameters. -/
theorem copies_eval {vOff : Nat} {prog : ProgEnv} {env : VarEnv} {J : JPEnv} {h : Heap} {body : Code}
    {Q : Val → Heap → Prop} :
    ∀ {ps : List Param} {args : List VarId} {vs : List Val} {envP envP' envA : VarEnv},
      bindParamList ps vs envP = some envP' → args.mapM env.lookup? = some vs →
      (∀ v ∈ vs, valWellFormed h v = true) → (∀ a ∈ args, a < vOff) → EnvSub vOff envP envA →
      (∀ x, x < vOff → envA.lookup? x = env.lookup? x) →
      (∀ envA', EnvSub vOff envP' envA' → OmniEval prog envA' J h body Q) →
      OmniEval prog envA J h (bindCopies (argCopies vOff ps args) body) Q
  | [], [], [], envP, envP', envA, hb, _, _, _, hE, _, hK => by
    simp only [bindParamList, Option.some.injEq] at hb
    subst hb
    exact hK envA hE
  | p :: ps, a :: args, v :: vs, envP, envP', envA, hb, hm, hw, ha, hE, hAg, hK => by
    simp only [bindParamList] at hb
    obtain ⟨v', vs', hv', hr, hvs⟩ := mapM_cons_some hm
    cases hvs
    simp only [argCopies, List.zip_cons_cons, List.map_cons, bindCopies]
    have hav : envA.lookup? a = some v := by
      rw [hAg a (ha a List.mem_cons_self)]; exact hv'
    refine .letOp (argVals := [v]) (v := v) (by simp [List.mapM_cons, hav]) ?_ ?_
    · simp [evalPrimOp, hw v List.mem_cons_self]
    · refine copies_eval hb hr (fun w hw' => hw w (List.mem_cons_of_mem _ hw'))
        (fun b hb' => ha b (List.mem_cons_of_mem _ hb')) (envSub_bind hE p.id v) (fun x hx => ?_) hK
      rw [lookup_bind]
      have : x ≠ p.id + vOff := by omega
      simp only [this, ↓reduceIte]
      exact hAg x hx
  | [], _ :: _, _, _, _, _, hb, hm, _, _, _, _, _ => by
    obtain ⟨_, _, _, _, rfl⟩ := mapM_cons_some hm
    simp [bindParamList] at hb
  | _ :: _, [], _, _, _, _, hb, hm, _, _, _, _, _ => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hm
    subst hm
    simp [bindParamList] at hb
  | [], [], _ :: _, _, _, _, _, hm, _, _, _, _, _ => by simp at hm

theorem envSub_nil (vOff : Nat) (env : VarEnv) : EnvSub vOff [] env := by
  intro x v hx; simp [VarEnv.lookup?] at hx

/-- **The call site.** With well-formed arguments, fresh shifted variables and join points,
    the inlined call `jp retJp [dst] k (copies; tr body)` simulates `OmniEval.callInternal`.
    The continuation runs under the return join point; relating that to the caller's own join
    points is the job of the pass-level join-point relation. -/
theorem inline_call_eval {vOff jpOff retJp : Nat} {prog : ProgEnv} {env : VarEnv} {jps : JPEnv}
    {h : Heap} {rp : Param} {args : List VarId} {k : Code} {Q : Val → Heap → Prop} {d : Decl}
    {argVals : List Val} {calleeEnv : VarEnv} {Qmid : Val → Heap → Prop}
    (hm : args.mapM env.lookup? = some argVals)
    (hb : bindParamList d.params argVals [] = some calleeEnv)
    (hbody : OmniEval prog calleeEnv [] h d.body Qmid)
    (hk : ∀ v hMid, Qmid v hMid → OmniEval prog (env.bind rp.id v)
      (.mk retJp [rp] env jps k :: jps.filter (fun e => e.id != retJp)) hMid k Q)
    (hwf : ∀ v ∈ argVals, valWellFormed h v = true) (hargs : ∀ a ∈ args, a < vOff)
    (hjps : ∀ e ∈ jps, e.id < jpOff) (hB : d.body.maxJp + jpOff < retJp) :
    OmniEval prog env jps h
      (.jp retJp [rp] k (bindCopies (argCopies vOff d.params args) (tr vOff jpOff retJp d.body))) Q := by
  refine .jp (copies_eval hb hm hwf hargs (envSub_nil vOff env) (fun _ _ => rfl) (fun envA' hE => ?_))
  have hRet : (JPEntry.mk retJp [rp] env jps k :: jps.filter (fun e => e.id != retJp)).find?
      (fun e => e.id == retJp) = some (.mk retJp [rp] env jps k) := by
    simp [JPEntry.id]
  have hT : ∀ e ∈ JPEntry.mk retJp [rp] env jps k :: jps.filter (fun e => e.id != retJp),
      e.id < jpOff ∨ e.id = retJp := by
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact Or.inr rfl
    · exact Or.inl (hjps e (List.mem_filter.mp he).1)
  have := inline_body_eval (pre := []) hRet hT hbody hE trivial hB hk
  simpa using this

end LeanNative.Proofs.Passes.InlineShift
