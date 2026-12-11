import LeanNative.Proofs.Passes.InlOwnInv
import LeanNative.Proofs.Passes.OwnClosure2

/-!
# The ownership invariant for the inlining simulation, part 1 (`InlOwnOwn1`)

The reference half of the ownership simulation `perceus_osimP`: the frame invariant `FInv`, the
checker `okCode`, `decOK`, `callsIn` and the join-point relation `OJpsRel`. The optimized copy of
the join points is existential and related by the identity renaming `idA`, so the maintenance
lemmas of `OJpsRel` are reused unchanged. A frame is `(rt, R, h₀)`: the return kind, the credit
and the entry heap; its postcondition is `OPost rt R h₀`.

This file: the invariant, `ret`, `jmp` and well-formed call arguments.
-/

namespace LeanNative.Proofs.Passes.InlOwn

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Semantics
open LeanNative.Transform.PerceusReuse (perceusCode)
open LeanNative.Proofs.Passes.HeapRename
open LeanNative.Proofs.Passes.Own

/-- The identity renaming. -/
def idA : AMap := fun a => some a

theorem valRel_idA : ∀ v : Val, ValRel idA v v
  | .ptr a => ⟨a, rfl, rfl⟩
  | .word _ _ => rfl
  | .imm _ => rfl
  | .unit => rfl

/-- The heap is self-related by the identity below `nextAddr`: live cells and their fields are below
    `nextAddr`, counts are positive, keys distinct. -/
def HSelf (h : Heap) : Prop := HeapRel 0 (idBelow h.nextAddr) h h

/-- External calls keep `HSelf` (implied by `ExtRename 0` and `ExternDet`, see `extSelf_of`). -/
def ExtSelf (prog : ProgEnv) : Prop :=
  ∀ fn args h Q, prog.extCall fn args h Q → HSelf h → (∀ v ∈ args, valWellFormed h v = true) →
    ∃ Qy, prog.extCall fn args h Qy ∧ ∀ v h', Qy v h' → Q v h' ∧ HSelf h'

/-- Frames of the ownership invariant: return kind, credit, entry heap. -/
abbrev OFr := Bool × List Val × Heap

/-- **The ownership invariant** of a reference state. -/
def oI (sig : Sig) (P : String → Bool) (F : OFr) (env : VarEnv) (jps : JPEnv) (h : Heap) (c : Code) : Prop :=
  ∃ S jpsO, FInv S F.2.1 env h ∧ Pres F.2.1 F.2.2 h ∧ OJpsRel sig F.1 idA S env S S.2.2 jps jpsO ∧
    okCode sig F.1 S c = true ∧ decOK c = true ∧ callsIn P c = true ∧ JsCalls P jps ∧ HSelf h

/-- What a frame returns. -/
def oPo (F : OFr) (v : Val) (h : Heap) : Prop := OPost F.1 F.2.1 F.2.2 v h ∧ HSelf h

variable {sig : Sig} {P : String → Bool}

theorem mapM_mem_of {f : VarId → Option Val} : ∀ {xs : List VarId} {vs : List Val},
    xs.mapM f = some vs → ∀ {v : Val}, v ∈ vs → ∃ x ∈ xs, f x = some v
  | [], vs, h, v, hv => by simp at h; subst h; simp at hv
  | x :: xs, vs, h, v, hv => by
    simp only [List.mapM_cons, Option.bind_eq_bind] at h
    cases hx : f x with
    | none => simp [hx] at h
    | some w =>
      cases hr : xs.mapM f with
      | none => simp [hx, hr] at h
      | some ws =>
        simp only [hx, hr, Option.bind_some, Option.pure_def, Option.some.injEq] at h
        subst h
        rcases List.mem_cons.mp hv with rfl | hv
        · exact ⟨x, List.mem_cons_self, hx⟩
        · obtain ⟨y, hy, hyv⟩ := mapM_mem_of hr hv
          exact ⟨y, List.mem_cons_of_mem _ hy, hyv⟩

/-- A usable variable holds a well-formed value. -/
theorem usable_wf {S : OSt} {R : List Val} {env : VarEnv} {h : Heap} (hF : FInv S R env h) {x : VarId}
    {v : Val} (hu : varU S x = true) (hl : env.lookup? x = some v) : valWellFormed h v = true := by
  unfold varU at hu
  split at hu
  · rename_i c hc
    cases v with
    | ptr a =>
      have hcv : cv env c = .ptr a := Option.some.inj ((lookup_cv hF hc).symm.trans hl)
      obtain ⟨o, ho⟩ := reach_live hF.2.2.2.2.1 (usable_reach' hF.2.2.2.2.2.2 hu a hcv)
      simp [valWellFormed, Heap.isLive, ho]
    | _ => rfl
  · cases hu

theorem oI_args {F : OFr} {env : VarEnv} {jps : JPEnv} {h : Heap} {d : VarId} {t : LNIRType} {fn : String}
    {as : List VarId} {k : Code} {vs : List Val} (hI : oI sig P F env jps h (.call d t fn as k))
    (hm : as.mapM env.lookup? = some vs) : ∀ v ∈ vs, valWellFormed h v = true := by
  obtain ⟨S, -, hF, -, -, hS, -⟩ := hI
  simp only [okCode, Bool.and_eq_true, List.all_eq_true] at hS
  intro v hv
  obtain ⟨x, hx, hxl⟩ := mapM_mem_of hm hv
  exact usable_wf hF (hS.1.1 x hx) hxl

theorem oI_ret {F : OFr} {env : VarEnv} {jps : JPEnv} {h : Heap} {x : VarId} {v : Val}
    (hI : oI sig P F env jps h (.ret x)) (hl : env.lookup? x = some v) : oPo F v h := by
  obtain ⟨S, -, hF, hP, -, hS, -, -, -, hH⟩ := hI
  obtain ⟨rt, R, h₀⟩ := F
  refine ⟨?_, hH⟩
  simp only [okCode, Bool.and_eq_true] at hS
  obtain ⟨-, hk⟩ := hS
  have hI := hF.2.2.2.2.1
  cases rt
  · simp only [Bool.false_eq_true, ↓reduceIte, Option.isSome_iff_exists] at hk
    obtain ⟨S', hT⟩ := hk
    obtain ⟨c, hc, -, -, -, -, hsh, hpc⟩ := take_spec hF.1 hF.2.2.2.2.2.2 hT
    rw [Option.some.inj ((lookup_cv hF hc).symm.trans hl)] at hsh hpc
    simp only [List.replicate_one] at hpc
    refine ⟨rcInv_sub hI (fun a => ?_), hP, hF.2.2.2.2.2.1, fun e => by simp at e, fun _ => hsh⟩
    have := hpc a
    simp only [pc_append]; omega
  · simp only [↓reduceIte] at hk
    have hn := nonptr_of_varNonPtr hF hk hl
    refine ⟨rcInv_sub hI (fun a => ?_), hP, hF.2.2.2.2.2.1, fun _ => hn, fun e => by simp at e⟩
    simp only [pc_append]
    have : pc a [v] = 0 := by have := pc_nonptr hn a 1; simpa using this
    omega

theorem oI_jmp {F : OFr} {env : VarEnv} {jps : JPEnv} {h : Heap} {id : JoinPointId} {args : List VarId}
    {argVals : List Val} {params : List Param} {capEnv : VarEnv} {capJps : List JPEntry} {body : Code}
    {env' : VarEnv} (hI : oI sig P F env jps h (.jmp id args)) (hm : args.mapM env.lookup? = some argVals)
    (hf : jps.find? (fun e => e.id == id) = some (JPEntry.mk id params capEnv capJps body))
    (hb : bindParamList params argVals capEnv = some env') :
    ∃ F', oI sig P F' env' (JPEntry.mk id params capEnv capJps body :: capJps.filter (fun e => e.id != id))
      h body ∧ ∀ v h', oPo F' v h' → oPo F v h' := by
  obtain ⟨S, jpsO, hF, hP, hJ, hS, -, -, hjc, hH⟩ := hI
  obtain ⟨rt, R, h₀⟩ := F
  simp only [okCode, Bool.and_eq_true] at hS
  obtain ⟨-, hS⟩ := hS
  split at hS
  · rename_i a need ps rel hfs
    simp only [Bool.and_eq_true] at hS
    obtain ⟨-, hS⟩ := hS
    split at hS
    · rename_i S1 hpay
      simp only [Bool.and_eq_true] at hS
      obtain ⟨hbj, hneed⟩ := hS
      obtain ⟨je, eO, hjf, hof, hrel⟩ := ojps_find id hJ hf
      rw [hfs, Option.some.injEq] at hjf
      subst hjf
      cases eO with
      | mk i' ps' capO cjO bO =>
      simp only [OJPRel] at hrel
      obtain ⟨h1, h2, h3, h4, Sd, ov', hn, hr', ⟨Sb, hbp, hokb⟩, hdk, rfl, hW, hOl, hcap, hun, hrelv, hJn⟩ :=
        hrel
      subst h1; subst h2; subst h3; subst h4; subst hn
      obtain ⟨L, hFb, hUb⟩ := finv_body hF hpay hm hbj hneed hW hOl hcap (fun x hx => (hun x hx).1) hbp hb
      obtain ⟨hb1, hb2, hb3, -, -, hfr⟩ := bindParams_spec (swf_restrict hW _ _) hbp
      have hnotp : ∀ x, lk Sd.1 x ≠ none → x ∉ ps'.map (·.id) := fun x hx hm => by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm; exact hx (hfr p hp)
      have hEnv : ∀ x, lk Sd.1 x ≠ none → env'.lookup? x = env.lookup? x := fun x hx => by
        obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp hx
        rw [bpl_notin hb (hnotp x hx), hcap x c hc]
      have hOSb : Older Sd Sb := ⟨⟨_, hb1⟩, _, restrict Sd _, hb2, shp_symm (shp_restrict _ _)⟩
      have hje := jsCalls_find hjc hf
      simp only [JCalls] at hje
      refine ⟨(rt, R ++ L, h), ⟨Sb, JPEntry.mk i' ps' capO cjO (perceusCode ov' body) ::
        cjO.filter (fun e => e.id != i'), hFb, pres_refl (rcInv_sub hFb.2.2.2.2.1 (fun a => by
        simp only [pc_append]; omega)), ?_, hokb, hdk, hje.1, ⟨⟨hje.1, hje.2⟩, jsCalls_filter _ hje.2⟩, hH⟩,
        fun v h' hp => ⟨opost_credit hP hp.1, hp.2⟩⟩
      rw [hb3]
      refine ⟨⟨rfl, rfl, rfl, rfl, Sd, ov', rfl, hr', ⟨Sb, hbp, hokb⟩, hdk, rfl, hW, hOSb,
        fun x c hc => (hEnv x (by rw [hc]; simp)).symm ▸ hcap x c hc ▸ rfl, hun,
        fun x c hc hu => hrelv x c hc (hUb x (by rw [hc]; simp) hu), ?_⟩, ?_⟩
      · exact ojps_transfer (older_refl Sd) hEnv hUb (fun _ _ _ _ _ _ h => h) hJn
      · exact ojps_transfer hOSb hEnv hUb (fun _ _ _ _ _ _ h => h) (ojps_filter _ hJn)
    · cases hS
  · cases hS

end LeanNative.Proofs.Passes.InlOwn
