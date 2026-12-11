import LeanNative.Proofs.Passes.InlOwnOwn1

/-!
# The ownership invariant for the inlining simulation, part 2 (`InlOwnOwn2`)

Calls: the callee runs under the credit `R ++ FT S1 env` from the call heap (`call_pre`,
`finv_entry`), and its `OPost` restores the caller's invariant (`after_call`, with the identity
renaming on both sides).
-/

namespace LeanNative.Proofs.Passes.InlOwn

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Semantics
open LeanNative.Proofs.Passes.HeapRename
open LeanNative.Proofs.Passes.Own

theorem optValRel_idA : ∀ o : Option Val, OptValRel idA o o
  | none => trivial
  | some v => valRel_idA v

theorem inRange_idA (env : VarEnv) : InRange idA env := fun _ b _ => ⟨b, rfl⟩

mutual
theorem jInR_idA : ∀ e : JPEntry, JInR idA e
  | .mk _ _ cap cj _ => ⟨inRange_idA cap, jsInR_idA cj⟩
theorem jsInR_idA : ∀ l : List JPEntry, JsInR idA l
  | [] => trivial
  | e :: r => ⟨jInR_idA e, jsInR_idA r⟩
end

variable {sig : Sig} {P : String → Bool}

theorem hself_live {h : Heap} (H : HSelf h) {a : Addr} (ha : h.isLive a = true) : a < h.nextAddr :=
  let ⟨b, hb⟩ := H.2.2.2.2.2.1 a ha; (H.2.2.2.2.1 a b hb).1

theorem valRel_idB {h : Heap} (H : HSelf h) {v : Val} (hw : valWellFormed h v = true) :
    ValRel (idBelow h.nextAddr) v v := by
  cases v with
  | ptr a => exact ⟨a, idBelow_of_lt (hself_live H hw), rfl⟩
  | _ => rfl

theorem hself_rcDec {h h' : Heap} (H : HSelf h) {v : Val} {n : Nat} (hw : valWellFormed h v = true)
    (hD : heapRcDec h v n = some h') : HSelf h' := by
  obtain ⟨hO', e, H'⟩ := heapRcDec_rel H (valRel_idB H hw) hD
  rw [hD, Option.some.injEq] at e
  subst e
  exact heapRel_self H'

theorem hself_rcInc {h h' : Heap} (H : HSelf h) {v : Val} {n : Nat} (hw : valWellFormed h v = true)
    (hi : heapRcInc h v n = some h') : HSelf h' := by
  obtain ⟨hO', e, H'⟩ := heapRcInc_rel H (valRel_idB H hw) hi
  rw [hi, Option.some.injEq] at e
  subst e
  exact heapRel_self H'

theorem hself_alloc {h h' : Heap} (H : HSelf h) {tag : Nat} {objs : List Val} {scs : List (ScalarTy × BitVec 64)}
    {v : Val} (hw : ∀ u ∈ objs, valWellFormed h u = true) (ha : heapAlloc h tag objs scs = some (v, h')) :
    HSelf h' := by
  obtain ⟨ρ', w, hO', e, -, -, H'⟩ := heapAlloc_rel' H (valsRel_id_of_bound (fun b hb =>
    hself_live H (hw _ hb))) ha
  rw [ha, Option.some.injEq, Prod.mk.injEq] at e
  obtain ⟨-, rfl⟩ := e
  exact heapRel_self H'

/-- The caller's invariant after a call whose result satisfies the callee's `OPost`. -/
theorem oI_after {rt rt' : Bool} {R : List Val} {h₀ h h' : Heap} {S S1 S2 : OSt} {env : VarEnv}
    {jps jpsO : JPEnv} {dst : VarId} {v : Val} {k : Code} (hF : FInv S R env h) (hP : Pres R h₀ h)
    (hJ : OJpsRel sig rt idA S env S S.2.2 jps jpsO) (hF1 : FInv S1 R env h) (hTL : TokLe S1.2.1 S.2.1)
    (e11 : S1.1 = S.1) (e12 : S1.2.2 = S.2.2) (hf : fresh S1 dst (if rt' then (0, 1, 0) else (1, 0, 0)) = some S2)
    (hok : okCode sig rt S2 k = true) (hd : decOK k = true) (hc : callsIn P k = true) (hjc : JsCalls P jps)
    (hpost : OPost rt' (R ++ FT S1.2.1 env) h v h') (hH : HSelf h') : oI sig P (rt, R, h₀) (env.bind dst v) jps h' k := by
  obtain ⟨a1, a2, -, -, -, -, -, -, a9⟩ := after_call (ρ₀ := fun _ => none) (ρr := idA) (ρ' := idA)
    (envO := env) (w := v) hF hF1 hTL e11 e12 hf hP (fun _ _ e => by cases e) (rangeSub_refl _)
    (fun _ _ e => by cases e) (fun x _ => optValRel_idA _) (inRange_idA env) (jsInR_idA jpsO) hJ
    (fun _ _ _ e => e) (rangeSub_refl _) hpost (valRel_idA v)
  exact ⟨S2, jpsO, a1, a2, a9, hok, hd, hc, hjc, hH⟩

theorem oI_callInt {prog : ProgEnv}
    (hsig : ∀ fn n d, prog.decls.find? (·.name == fn) = some d → sig fn n = (d.params, d.retTy != .obj))
    (hOK : ∀ fn d, prog.decls.find? (·.name == fn) = some d → P fn = true →
      okDecl sig d = true ∧ decOK d.body = true ∧ callsIn P d.body = true)
    {F : OFr} {env : VarEnv} {jps : JPEnv} {h : Heap} {dst : VarId} {ty : LNIRType} {fn : String}
    {args : List VarId} {k : Code} {vs : List Val} {dd : Decl} {ce : VarEnv}
    (hI : oI sig P F env jps h (.call dst ty fn args k)) (hm : args.mapM env.lookup? = some vs)
    (hf : prog.decls.find? (·.name == fn) = some dd) (hb : bindParamList dd.params vs [] = some ce) :
    ∃ F', oI sig P F' ce [] h dd.body ∧ ∀ v h', oPo F' v h' → oI sig P F (env.bind dst v) jps h' k := by
  obtain ⟨S, jpsO, hF, hP, hJ, hS, hd, hc, hjc, hH⟩ := hI
  obtain ⟨rt, R, h₀⟩ := F
  simp only [callsIn, Bool.and_eq_true] at hc
  simp only [decOK] at hd
  obtain ⟨hokd, hdb, hcb⟩ := hOK fn dd hf hc.1
  simp only [okCode, Bool.and_eq_true, List.all_eq_true, hsig fn args.length dd hf] at hS
  obtain ⟨⟨-, -⟩, hS⟩ := hS
  split at hS
  · rename_i S1 hpay
    simp only [Bool.and_eq_true] at hS
    obtain ⟨hbo, hS⟩ := hS
    split at hS
    · rename_i S2 hf2
      obtain ⟨hCP, hF1, hTL, e11, e12⟩ := call_pre hF hpay hm hbo
      unfold okDecl at hokd
      split at hokd
      · rename_i Sc hbpc
        have hJc : Sc.2.2 = [] := (bindParams_spec (S := ([], [], [])) ⟨List.nodup_nil,
          fun _ h => absurd h List.not_mem_nil, fun _ _ h => by simp [lk] at h,
          fun _ h => absurd h List.not_mem_nil⟩ hbpc).2.2.1
        refine ⟨(dd.retTy != .obj, R ++ FT S1.2.1 env, h), ⟨Sc, [], finv_entry hCP hbpc hb,
          pres_refl (rcInv_sub hCP.2.1 (fun a => by simp only [pc_append]; omega)), by rw [hJc]; trivial,
          hokd, hdb, hcb, trivial, hH⟩, fun v h' hp => ?_⟩
        exact oI_after hF hP hJ hF1 hTL e11 e12 hf2 hS hd hc.2 hjc hp.1 hp.2
      · cases hokd
    · cases hS
  · cases hS

theorem oI_callExt {prog : ProgEnv} (hExt : ExtOwn sig prog) (hXS : ExtSelf prog) {F : OFr} {env : VarEnv} {jps : JPEnv} {h : Heap}
    {dst : VarId} {ty : LNIRType} {fn : String} {args : List VarId} {k : Code} {vs : List Val}
    {Qx : Val → Heap → Prop} (hI : oI sig P F env jps h (.call dst ty fn args k))
    (hm : args.mapM env.lookup? = some vs) (hf : prog.decls.find? (·.name == fn) = none)
    (hx : prog.extCall fn vs h Qx) :
    ∃ Qy, prog.extCall fn vs h Qy ∧ ∀ v h', Qy v h' → Qx v h' ∧ oI sig P F (env.bind dst v) jps h' k := by
  have hwf := oI_args hI hm
  obtain ⟨S, jpsO, hF, hP, hJ, hS, hd, hc, hjc, hH⟩ := hI
  obtain ⟨rt, R, h₀⟩ := F
  simp only [callsIn, Bool.and_eq_true] at hc
  simp only [decOK] at hd
  simp only [okCode, Bool.and_eq_true, List.all_eq_true] at hS
  obtain ⟨⟨-, -⟩, hS⟩ := hS
  split at hS
  · rename_i S1 hpay
    simp only [Bool.and_eq_true] at hS
    obtain ⟨hbo, hS⟩ := hS
    split at hS
    · rename_i S2 hf2
      obtain ⟨hCP, hF1, hTL, e11, e12⟩ := call_pre hF hpay hm hbo
      have hlen : args.length = vs.length := mapM_length' hm
      rw [hlen] at hCP hf2
      obtain ⟨Qy, hy, hyq⟩ := hXS fn vs h _ (hExt fn vs h Qx _ hf hx hCP) hH hwf
      exact ⟨Qy, hy, fun v h' hq => let ⟨⟨hq, hp⟩, hH'⟩ := hyq v h' hq
        ⟨hq, oI_after hF hP hJ hF1 hTL e11 e12 hf2 hS hd hc.2 hjc hp hH'⟩⟩
    · cases hS
  · cases hS

end LeanNative.Proofs.Passes.InlOwn
