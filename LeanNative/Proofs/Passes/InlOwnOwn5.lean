import LeanNative.Proofs.Passes.InlOwnOwn4
import LeanNative.Proofs.Passes.InlOwnSim

/-!
# The inlining half of InlineCases on the ownership fragment (`InlOwnOwn5`)

`invOK_own`: the ownership invariant `oI` is closed under evaluation. With
`inline_modRefinesOn_of_inv` this gives **`inline_modRefinesOn_own`**: on every checked,
call-closed set of declarations (`ownClosed`, the hypothesis of `perceus_modRefinesOn_of_ownClosed`)
and distinct names, `inlineModule` refines the module under `callAdm`. The oracle hypotheses are
`ExtOwn` (as for Perceus) and `ExtSelf`, which follows from `ExtRename 0` and `ExternDet` (`extSelf_of`).
-/

namespace LeanNative.Proofs.Passes.InlOwn

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Semantics
open LeanNative.Proofs.Passes.HeapRename
open LeanNative.Proofs.Passes.ModRefines
open LeanNative.Proofs.Passes.Own
open LeanNative.Proofs.Passes.InlineFold (inlineModule)
open LeanNative.Proofs.Passes.InlineDupReject (NamesNodup)

theorem extSelf_of {prog : ProgEnv} (hR : ExtRename 0 prog) (hD : ExternDet prog) : ExtSelf prog :=
  fun fn args h Q hq H hw =>
    ⟨_, hD fn args h Q _ hq (hR fn args args h h _ Q hq H
      (valsRel_id_of_bound (fun _ hb => hself_live H (hw _ hb)))),
      fun _ _ ⟨hq', ⟨_, _, _, _, _, _, H'⟩⟩ => ⟨hq', heapRel_self H'⟩⟩

theorem invOK_own {prog : ProgEnv} {sig : Sig} {P : String → Bool}
    (hsig : ∀ fn n d, prog.decls.find? (·.name == fn) = some d → sig fn n = (d.params, d.retTy != .obj))
    (hOK : ∀ fn d, prog.decls.find? (·.name == fn) = some d → P fn = true →
      okDecl sig d = true ∧ decOK d.body = true ∧ callsIn P d.body = true)
    (hExt : ExtOwn sig prog) (hXS : ExtSelf prog) : InvOK prog (oI sig P) oPo := by
  refine ⟨fun _ _ _ _ _ _ hI hl => oI_ret hI hl, fun _ _ _ _ _ _ _ _ hI => oI_letLit hI,
    fun _ _ _ _ _ _ _ _ _ _ _ hI hm he => oI_letOp hI hm he,
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ hI hm _ ha => oI_alloc hI hm ha,
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ⟨_, _, _, _, _, hS, _⟩ => by simp [okCode] at hS,
    fun _ _ _ _ _ _ _ _ _ hI hl hi => oI_rcInc hI hl hi, fun _ _ _ _ _ _ _ _ _ hI hl hD => oI_rcDec hI hl hD,
    fun _ _ _ _ _ _ _ _ _ _ hI hm => oI_args hI hm,
    fun _ _ _ _ _ _ _ _ _ _ _ _ hI hm hf hb => oI_callInt hsig hOK hI hm hf hb,
    fun _ _ _ _ _ _ _ _ _ _ _ hI hm hf hx => oI_callExt hExt hXS hI hm hf hx,
    fun _ _ _ _ _ _ _ _ _ _ hI hs hm => oI_cases hI hs hm, fun _ _ _ _ _ _ _ _ hI => oI_jp hI,
    fun _ _ _ _ _ _ _ _ _ _ _ _ hI hm hf hb => oI_jmp hI hm hf hb, fun _ _ _ _ _ _ _ hI => oI_guard hI⟩

/-- **The inlining half of InlineCases on checked call-closed sets.** -/
theorem inline_modRefinesOn_own {ext : ExtOracle} {extSig : Sig} {m : Module} (S : List String)
    (hN : NamesNodup m) (hExt : ExtOwn (sigOf extSig m) (progOf ext m)) (hXS : ExtSelf (progOf ext m))
    (hS : ownClosed extSig m S = true) : ModRefinesOn (· ∈ S) ext callAdm m (inlineModule m) := by
  have hsig : ∀ fn n d, (progOf ext m).decls.find? (·.name == fn) = some d →
      sigOf extSig m fn n = (d.params, d.retTy != .obj) := fun fn n d hf => by
    unfold sigOf; rw [show m.decls = (progOf ext m).decls from rfl, hf]
  refine inline_modRefinesOn_of_inv hN _ callAdm (oI (sigOf extSig m) (inOrExt m S)) oPo
    (invOK_own hsig (fun _ _ hf hp => ownClosed_ok hS hf hp) hExt hXS) ?_
  intro fn d roots env h hd hfS hA
  have hP : inOrExt m S fn = true := by simp [inOrExt, hfS]
  obtain ⟨hok, hdec, hcl⟩ := ownClosed_ok hS hd hP
  refine ⟨?_, fun x v hx => ?_⟩
  · unfold okDecl at hok
    split at hok
    · rename_i Sc hbpc
      obtain ⟨R, hF, -⟩ := finv_adm hA hbpc
      have hW := hA.1.1
      have hJc : Sc.2.2 = [] := (bindParams_spec (S := ([], [], [])) ⟨List.nodup_nil,
        fun _ h => absurd h List.not_mem_nil, fun _ _ h => by simp [lk] at h,
        fun _ h => absurd h List.not_mem_nil⟩ hbpc).2.2.1
      exact ⟨(d.retTy != .obj, R, h), Sc, [], hF,
        pres_refl (rcInv_sub hF.2.2.2.2.1 (fun a => by simp only [pc_append]; omega)), by rw [hJc]; trivial,
        hok, hdec, hcl, trivial, heapRel_zero (heapRel_init hW)⟩
    · cases hok
  · exact Classical.byContradiction fun hn => by rw [hA.2.2.1 x hn] at hx; cases hx

end LeanNative.Proofs.Passes.InlOwn
