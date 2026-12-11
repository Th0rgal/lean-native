import LeanNative.Proofs.Passes.InlOwnCall
import LeanNative.Proofs.Passes.InlineFoldSim
import LeanNative.Proofs.Passes.InlineDupReject
import LeanNative.Proofs.Passes.OwnClosure2

/-!
# The inlining half of InlineCases, under any closed invariant (`LeanNative.Proofs.Passes.InlOwnSim`)

* **`inline_sim`**: every reference evaluation satisfies `IMotive` (induction on `OmniEval`).
* **`inline_modRefinesOn_of_inv`**: for any reference invariant `I` closed under evaluation
  (`InvOK`) that holds at the entry of the declarations satisfying `P`, with distinct declaration
  names, the inlining half `inlineModule` refines `m` on `P`.
-/

namespace LeanNative.Proofs.Passes.InlOwn

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Semantics
open LeanNative.Transform.InlineCases
open LeanNative.Proofs.Passes.ModRefines
open LeanNative.Proofs.Passes.InlineFold (inlineDecl inlineModule)
open LeanNative.Proofs.Passes.InlineDupReject (NamesNodup)
open LeanNative.Proofs.Passes.Own (ModRefinesOn)

section
variable {Fr : Type} {progR progO : ProgEnv} {I : Fr → VarEnv → JPEnv → Heap → Code → Prop}
  {Po : Fr → Val → Heap → Prop}

/-- **The inlining simulation.** -/
theorem inline_sim (hI : InvOK progR I Po) (hP : ProgInl progR progO) {env : VarEnv} {jps : JPEnv} {h : Heap}
    {c : Code} {Q : Val → Heap → Prop} (hev : OmniEval progR env jps h c Q) :
    IMotive progR progO I Po env jps h c Q := by
  induction hev with
  | ret hl hw hq => exact sim_ret hI hl hw hq
  | letLit _ ih => exact sim_letLit hI ih
  | letOp hm hp _ ih => exact sim_letOp hI hm hp ih
  | alloc hm hs ha _ ih => exact sim_alloc hI hm hs ha ih
  | reuse hl hm hs ha _ ih => exact sim_reuse hI hl hm hs ha ih
  | rcInc hl ha _ ih => exact sim_rcInc hI hl ha ih
  | rcDec hl ha _ ih => exact sim_rcDec hI hl ha ih
  | callInternal hm hf hb _ _ ihb ihk => exact sim_callInt hI hP hm hf hb ihb ihk
  | callExtern hm hf hx _ ihk => exact sim_callExt hI hP hm hf hx ihk
  | cases hl hm _ ih => exact sim_cases hI hl hm ih
  | jp _ ih => exact sim_jp hI ih
  | jmp hm hf hb _ ih => exact sim_jmp hI hm hf hb ih
  | guardTrue hg _ ih => exact sim_guard hI true hg (by simpa using ih)
  | guardFalse hg _ ih => exact sim_guard hI false hg (by simpa using ih)

end

theorem canon_of_nodup : ∀ {l : List Decl}, (l.map (·.name)).Nodup →
    ∀ d ∈ l, l.find? (·.name == d.name) = some d
  | [], _, _, hd => by simp at hd
  | a :: l, hN, d, hd => by
    rw [List.map_cons, List.nodup_cons] at hN
    rcases List.mem_cons.mp hd with rfl | hd
    · simp
    · have hne : (a.name == d.name) = false := by
        simp only [beq_eq_false_iff_ne]; intro he; exact hN.1 (he ▸ List.mem_map_of_mem hd)
      rw [List.find?_cons, hne]; exact canon_of_nodup hN.2 d hd

theorem find_inlineModule {m : Module} {fn : String} :
    (inlineModule m).decls.find? (·.name == fn) = (m.decls.find? (·.name == fn)).map (inlineDecl m.decls) := by
  simp only [inlineModule, List.find?_map]; rfl

theorem progInl_of_nodup (ext : ExtOracle) {m : Module} (hN : NamesNodup m) :
    ProgInl (progOf ext m) (progOf ext (inlineModule m)) := by
  refine ⟨rfl, fun fn h => ?_, fun fn d h => ?_, fun d hd => canon_of_nodup (l := m.decls) hN d hd⟩
  · simp only [progOf] at h ⊢; rw [find_inlineModule, h]; rfl
  · simp only [progOf] at h ⊢
    exact ⟨inlineDecl m.decls d, by rw [find_inlineModule, h]; rfl, rfl, rfl⟩

/-- **The inlining half refines every declaration whose entry satisfies a closed invariant.** -/
theorem inline_modRefinesOn_of_inv {Fr : Type} {ext : ExtOracle} {m : Module} (hN : NamesNodup m)
    (P : String → Prop) (Adm : DeclAdmitted) (I : Fr → VarEnv → JPEnv → Heap → Code → Prop)
    (Po : Fr → Val → Heap → Prop) (hI : InvOK (progOf ext m) I Po)
    (hEntry : ∀ fn d roots env h, m.decls.find? (·.name == fn) = some d → P fn → Adm fn d.params roots env h →
      (∃ F, I F env [] h d.body) ∧ ∀ x v, env.lookup? x = some v → x ∈ d.params.map (·.id)) :
    ModRefinesOn P ext Adm m (inlineModule m) := by
  intro fn d hd hp
  refine ⟨inlineDecl m.decls d, by rw [find_inlineModule, hd]; rfl, rfl, ?_⟩
  intro roots env h Q hA _ hev
  obtain ⟨⟨F, hF⟩, hdom⟩ := hEntry fn d roots env h hd hp hA
  have hdm : d.body.maxVar ≤ d.maxVar := Nat.le_max_right _ _
  exact inline_sim hI (progInl_of_nodup ext hN) hev F 3
    (m.decls.filter (fun c => c.name != d.name && !c.recursive)) (d.maxVar + 1) (d.body.maxJp + 1) 0 0
    (d.body.maxJp + 1) 0 none env [] [] [] Q _ hF
    (canon_filter (progR := progOf ext m) (fun d hd => canon_of_nodup (l := m.decls) hN d hd) _) (fun x v h => by simpa using h)
    (fun x v hx => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (hdom x v hx)
      have := params_le d p hp; jomega)
    (by jomega) (by jomega) (Nat.le_refl _) (Nat.le_refl _) (Nat.zero_le _) (by simp) trivial trivial
    (fun j hj => by cases hj) (fun v h hq => hq.1) (by simp [modeCode, ic, shift_zero, inlineDecl])

end LeanNative.Proofs.Passes.InlOwn
