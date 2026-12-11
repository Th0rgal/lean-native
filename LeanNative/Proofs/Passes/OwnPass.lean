import LeanNative.Proofs.Passes.OwnPass1
import LeanNative.Proofs.Passes.OwnReject

/-!
# The ownership pass theorem (`LeanNative.Proofs.Passes.OwnPass`)

**`perceus_modRefines_of_own`**: on every module in the ownership fragment `OwnFrag extSig`
(`OwnOK extSig` and `decOK` bodies), the Perceus pass refines the module under `callAdm`, for every
external oracle that renames addresses (`ExtRename 0`) and honours the ownership contract of its
signatures (`ExtOwn`, the external-call hypothesis, see `OwnCall3`).

* `ExtOwnSig extSig ext` (`ExtOwn` for every name) implies `ExtOwn (sigOf extSig m) (progOf ext m)`.
* Non-vacuity of the hypotheses: the oracle `extConst` (every call returns `imm 0`, heap
  unchanged) satisfies both (`extOwnSig_const`, `extRename_const`).
* Non-vacuity of the theorem: `ownModule` (`dec x0; alloc`; the pass fuses into `reuse`, outside
  `LocalUnique`) is in the fragment (`perceus_modRefines_own_witness`).
-/

namespace LeanNative.Proofs.Passes.Own

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Semantics
open LeanNative.Proofs.Passes.HeapRename
open LeanNative.Proofs.Passes.ModRefines
open LeanNative.Transform.PerceusReuse (runDecl runModule)

/-- **The ownership fragment.** -/
def OwnFrag (extSig : Sig) (m : Module) : Prop := OwnOK extSig m ∧ ∀ d ∈ m.decls, decOK d.body = true

instance (extSig : Sig) : DecidablePred (OwnFrag extSig) := fun m =>
  inferInstanceAs (Decidable (_ ∧ ∀ d ∈ m.decls, _ = true))

/-- **The ownership pass theorem.** -/
theorem perceus_modRefines_of_own {ext : ExtOracle} {extSig : Sig} (m : Module)
    (hX : ExtRename 0 (progOf ext (runModule m))) (hExt : ExtOwn (sigOf extSig m) (progOf ext m))
    (hm : OwnFrag extSig m) : ModRefines ext callAdm m (runModule m) := by
  intro fn d hd
  refine ⟨runDecl d, find_run hd, rfl, ?_⟩
  rintro roots env h Q hA hQ hE
  have hmem := List.mem_of_find?_eq_some hd
  have hok := hm.1 d hmem
  unfold okDecl at hok
  split at hok
  · rename_i Sc hbpc
    obtain ⟨R, hF, hrR⟩ := finv_adm hA hbpc
    obtain ⟨⟨hW, henv, hroots, -⟩, -⟩ := hA
    have hJc : Sc.2.2 = [] := (bindParams_spec (S := ([], [], [])) ⟨List.nodup_nil,
      fun _ h => absurd h List.not_mem_nil, fun _ _ h => by simp [lk] at h,
      fun _ h => absurd h List.not_mem_nil⟩ hbpc).2.2.1
    have hsig : ∀ fn n d, (progOf ext m).decls.find? (·.name == fn) = some d →
        sigOf extSig m fn n = (d.params, d.retTy != .obj) := fun fn n d hf => by
      unfold sigOf; rw [show m.decls = (progOf ext m).decls from rfl, hf]
    have hS := (perceus_osim (progR := progOf ext m) (progO := progOf ext (runModule m)) rfl rfl hX hsig
      (fun d hd => ⟨hm.1 d hd, hm.2 d hd⟩) hExt hE (d.retTy != .obj) (hm.2 d hmem)).1
      (S := Sc) (h₀ := h) (ρ₀ := restrictTo (idBelow h.nextAddr) (Reach R h)) (ρr := idBelow h.nextAddr)
      (jpsO := []) (ov := (d.params.filter (·.ty == .obj)).map (·.id))
      hF (pres_refl (rcInv_sub hF.2.2.2.2.1 (fun a => by simp only [pc_append]; omega)))
      (fun _ _ e => (restrictTo_some e).2) (rangeSub_refl _) (fun _ _ e => (restrictTo_some e).1)
      (heapRel_zero (heapRel_init hW)) (envRel_mono (aext_refl _) (fun _ hx => absurd hx List.not_mem_nil)
        (envRel_init henv)) (fun x b hx => ⟨b, idBelow_of_lt (henv x b hx)⟩) trivial
      (by rw [hJc]; trivial) hok
    refine OmniEval.mono hS (fun w hO hL => ?_)
    obtain ⟨ρ', hA', -, v, hR, ⟨hq, -⟩, hv, H'⟩ := hL
    exact hQ v hR w hO (obsEquiv_of_fixed H' hv (fun r hr =>
      hA' r r (by rw [restrictTo_of (hrR r hr)]; exact idBelow_of_lt (hroots r hr)))) hq
  · cases hok

/-- `ExtOwn` for every name, independent of the module. -/
def ExtOwnSig (extSig : Sig) (ext : ExtOracle) : Prop :=
  ∀ (fn : String) (args : List Val) (h : Heap) (Q : Val → Heap → Prop) (R : List Val),
    ext fn args h Q → CallPre (extSig fn args.length).1 args h R →
    ext fn args h (fun v h' => Q v h' ∧ OPost (extSig fn args.length).2 R h v h')

theorem extOwn_of_sig {extSig : Sig} {ext : ExtOracle} (hE : ExtOwnSig extSig ext) (m : Module) :
    ExtOwn (sigOf extSig m) (progOf ext m) := fun fn args h Q R hf hx hC => by
  have hs : sigOf extSig m fn args.length = extSig fn args.length := by
    unfold sigOf; rw [show m.decls = (progOf ext m).decls from rfl, hf]
  rw [hs] at hC ⊢
  exact hE fn args h Q R hx hC

/-- The oracle whose every call returns `imm 0` and leaves the heap unchanged. -/
def extConst : ExtOracle := fun _ _ h Q => Q (.imm 0) h

theorem extOwnSig_const (extSig : Sig) : ExtOwnSig extSig extConst := fun _ _ h _ R hq hC => by
  have hI : RcInv h R := rcInv_sub hC.2.1 (fun a => by simp only [pc_append]; omega)
  refine ⟨hq, rcInv_sub hC.2.1 (fun a => ?_), pres_refl hI, hC.2.2.1,
    fun _ _ e => Val.noConfusion e, fun _ => trivial⟩
  have : pc a [Val.imm 0] = 0 := rfl
  simp only [pc_append]; omega

theorem extRename_const (m : Module) : ExtRename 0 (progOf extConst m) :=
  fun _ _ _ _ _ ρ _ hq H _ => ⟨ρ, aext_refl ρ, .imm 0, _, hq, rfl, H⟩

theorem ownModule_ownFrag (extSig : Sig) : OwnFrag extSig ownModule :=
  ⟨ownModule_ownOK extSig, fun d hd => by
    simp only [ownModule, List.mem_singleton] at hd
    subst hd; rfl⟩

/-- **Non-vacuity**: an instance where the pass fuses `dec x0; alloc` into `reuse`
    (`ownModule_fuses`), under the `imm 0` oracle. -/
theorem perceus_modRefines_own_witness (extSig : Sig) :
    ModRefines extConst callAdm ownModule (runModule ownModule) :=
  perceus_modRefines_of_own ownModule (extRename_const _) (extOwn_of_sig (extOwnSig_const extSig) _)
    (ownModule_ownFrag extSig)

end LeanNative.Proofs.Passes.Own
