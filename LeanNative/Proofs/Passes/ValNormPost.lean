import LeanNative.Transform.WordPeephole
import LeanNative.Proofs.Passes.ValNorm

/-!
# `OmniEval.norm_post`: normalization survives every execution (`LeanNative.Proofs.Passes.ValNormPost`)

Completes `ValNorm.lean`: `matchCases` and join-point environments preserve normalization, and
`OmniEval.norm_post` shows that from normalized inputs (with a normalizing external oracle,
`ExtNorm`) every outcome of a derivation is normalized. Pass simulations use it to know that
callee results are normalized. `addZeroCases_unnormalized_not_refines` is the concrete
counterexample showing why pass theorems must admit only normalized inputs.
-/

namespace LeanNative.Proofs.Passes.ValNorm

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Semantics

/-! ## Pattern matching -/

theorem matchCases_norm {scrut : Val} {h : Heap} {env : VarEnv} (hN : EnvNorm env)
    (hH : HeapNorm h) : ∀ {alts : List (Alt Code)} {d : Option Code} {env' : VarEnv} {b : Code},
      matchCases scrut h env alts d = some (env', b) → EnvNorm env'
  | [], d, env', b, hM => by
    simp only [matchCases, Option.map_eq_some_iff, Prod.mk.injEq] at hM
    obtain ⟨_, _, rfl, _⟩ := hM
    exact hN
  | .litAlt l body :: rest, d, env', b, hM => by
    simp only [matchCases] at hM
    split at hM
    · simp only [Option.some.injEq, Prod.mk.injEq] at hM
      rw [← hM.1]; exact hN
    · exact matchCases_norm hN hH hM
  | .ctorAlt tag ob sb body :: rest, d, env', b, hM => by
    simp only [matchCases] at hM
    split at hM
    · split at hM
      · simp only [Option.some.injEq, Prod.mk.injEq] at hM
        rw [← hM.1]; exact hN
      · exact matchCases_norm hN hH hM
    · split at hM
      · cases hM
      · rename_i o hl
        split at hM
        · split at hM
          · simp only [Option.some.injEq, Prod.mk.injEq] at hM
            rw [← hM.1]; exact hN
          · split at hM
            · simp only [Option.some.injEq, Prod.mk.injEq] at hM
              rw [← hM.1]
              refine foldl_bind_norm _ _ (foldl_bind_norm _ _ hN ?_) ?_
              · intro p hp
                exact lookup_objs_norm hH hl _ (List.of_mem_zip hp).2
              · intro p hp
                obtain ⟨⟨s, bv⟩, -, hq⟩ := List.mem_map.mp (List.of_mem_zip hp).2
                rw [← hq]
                exact valNorm_word_clamp s bv
            · cases hM
        · exact matchCases_norm hN hH hM
    · cases hM

/-! ## Join-point environments -/

mutual
/-- A join-point closure captured a normalized environment (recursively). -/
def JPEntryNorm : JPEntry → Prop
  | .mk _ _ cap cj _ => EnvNorm cap ∧ JpsNorm cj

/-- Every closure of a join-point environment is normalized. -/
def JpsNorm : List JPEntry → Prop
  | [] => True
  | e :: r => JPEntryNorm e ∧ JpsNorm r
end

theorem jpsNorm_filter (p : JPEntry → Bool) :
    ∀ {l : List JPEntry}, JpsNorm l → JpsNorm (l.filter p)
  | [], _ => by simp [JpsNorm]
  | e :: r, hn => by
    simp only [JpsNorm] at hn
    rw [List.filter_cons]
    split
    · exact ⟨hn.1, jpsNorm_filter p hn.2⟩
    · exact jpsNorm_filter p hn.2

theorem jpsNorm_find {id : JoinPointId} :
    ∀ {l : List JPEntry} {e : JPEntry}, JpsNorm l → l.find? (fun e => e.id == id) = some e →
      JPEntryNorm e
  | [], _, _, h => by simp at h
  | x :: r, e, hn, h => by
    simp only [JpsNorm] at hn
    rw [List.find?_cons] at h
    split at h
    · cases h; exact hn.1
    · exact jpsNorm_find hn.2 h

/-! ## Invariant preservation by `OmniEval` -/

theorem evalLit_norm (l : Lit) : ValNorm (evalLit l) := by
  cases l with
  | word s b => exact valNorm_word_clamp s b
  | imm _ => trivial
  | unit => trivial

/-- The external oracle maps normalized inputs to normalized outcomes. -/
def ExtNorm (prog : ProgEnv) : Prop :=
  ∀ fn args h Q, prog.extCall fn args h Q → (∀ v ∈ args, ValNorm v) → HeapNorm h →
    prog.extCall fn args h (fun v h' => Q v h' ∧ ValNorm v ∧ HeapNorm h')

theorem extNorm_none (decls : List Decl) :
    ExtNorm { decls := decls, extCall := fun _ _ _ _ => False } :=
  fun _ _ _ _ hF _ _ => hF

/-- **Normalization is an `OmniEval` invariant.** Starting from a normalized environment,
    join-point environment and heap, every outcome of a derivation returns a normalized value
    in a normalized heap (given a normalizing external oracle). -/
theorem OmniEval.norm_post {prog : ProgEnv} (hExt : ExtNorm prog) {env : VarEnv} {jps : JPEnv}
    {h : Heap} {c : Code} {Q : Val → Heap → Prop} (hE : OmniEval prog env jps h c Q) :
    EnvNorm env → JpsNorm jps → HeapNorm h →
      OmniEval prog env jps h c (fun v h' => Q v h' ∧ ValNorm v ∧ HeapNorm h') := by
  induction hE with
  | ret hx hwf hQ => intro hN _ hH; exact .ret hx hwf ⟨hQ, lookup_norm hN hx, hH⟩
  | letLit _ ih =>
    intro hN hJ hH
    exact .letLit (ih (bind_norm hN (evalLit_norm _)) hJ hH)
  | letOp hArgs hOp _ ih =>
    intro hN hJ hH
    exact .letOp hArgs hOp (ih (bind_norm hN (evalPrimOp_norm (mapM_norm hN hArgs) hH hOp)) hJ hH)
  | alloc hOb hSc hAl _ ih =>
    intro hN hJ hH
    obtain ⟨hv, hH'⟩ := heapAlloc_norm hH (mapM_norm hN hOb) hAl
    exact .alloc hOb hSc hAl (ih (bind_norm hN hv) hJ hH')
  | reuse hSl hOb hSc hRe _ ih =>
    intro hN hJ hH
    obtain ⟨hv, hH'⟩ := heapReuse_norm hH (mapM_norm hN hOb) hRe
    exact .reuse hSl hOb hSc hRe (ih (bind_norm hN hv) hJ hH')
  | rcInc hSrc hInc _ ih =>
    intro hN hJ hH
    exact .rcInc hSrc hInc (ih hN hJ (heapRcInc_norm hH hInc))
  | rcDec hSrc hDec _ ih =>
    intro hN hJ hH
    exact .rcDec hSrc hDec (ih hN hJ (heapRcDec_norm hH hDec))
  | callInternal hArgs hFn hBind _ _ ihBody ihK =>
    intro hN hJ hH
    have hcN := bindParamList_norm (mapM_norm hN hArgs) (fun _ h => by simp at h) hBind
    exact .callInternal hArgs hFn hBind (ihBody hcN trivial hH)
      (fun v hMid hq => ihK v hMid hq.1 (bind_norm hN hq.2.1) hJ hq.2.2)
  | callExtern hArgs hNoFn hExtC _ ihK =>
    intro hN hJ hH
    exact .callExtern hArgs hNoFn (hExt _ _ _ _ hExtC (mapM_norm hN hArgs) hH)
      (fun v hMid hq => ihK v hMid hq.1 (bind_norm hN hq.2.1) hJ hq.2.2)
  | cases hScrut hMatch _ ih =>
    intro hN hJ hH
    exact .cases hScrut hMatch (ih (matchCases_norm hN hH hMatch) hJ hH)
  | jp _ ih =>
    intro hN hJ hH
    exact .jp (ih hN ⟨⟨hN, hJ⟩, jpsNorm_filter _ hJ⟩ hH)
  | jmp hArgs hJp hBind _ ih =>
    intro hN hJ hH
    have he := jpsNorm_find hJ hJp
    simp only [JPEntryNorm] at he
    exact .jmp hArgs hJp hBind
      (ih (bindParamList_norm (mapM_norm hN hArgs) he.1 hBind) ⟨⟨he.1, he.2⟩, jpsNorm_filter _ he.2⟩ hH)
  | guardTrue hG _ ih => intro hN hJ hH; exact .guardTrue hG (ih hN hJ hH)
  | guardFalse hG _ ih => intro hN hJ hH; exact .guardFalse hG (ih hN hJ hH)

/-! ## Why normalization is required: a WordPeephole counterexample -/

/-- `t := 0:i8; y := add.i8 x t; cases y [0:i8 => ret y] default unreachable`. -/
def addZeroCasesCode : Code :=
  .letLit 1 (.scalar .i8) (.word .i8 0#64)
    (.letOp 2 (.scalar .i8) (.add .i8) [0, 1]
      (.cases 2 [.litAlt (.word .i8 0#64) (.ret 2)] (some .unreachable)))

/-- `WordPeephole` rewrites `add.i8 x 0` into `copy x`. -/
theorem addZeroCases_peephole :
    (LeanNative.Transform.WordPeephole.peepholeCode [] 3 addZeroCasesCode).1 =
      .letLit 1 (.scalar .i8) (.word .i8 0#64)
        (.letOp 2 (.scalar .i8) .copy [0]
          (.cases 2 [.litAlt (.word .i8 0#64) (.ret 2)] (some .unreachable))) := by
  rfl

/-- On an UNnormalized input `x = .word .i8 0x100` the rewrite is not a refinement: the source
    computes `y = 0` and returns, the rewritten code keeps `y = 0x100`, misses the literal
    alternative and reaches `unreachable`. Hence pass theorems admit only `EnvNorm` inputs. -/
theorem addZeroCases_unnormalized_not_refines :
    ¬ RefinesOn {} {} (fun _ env _ => env = [(0, .word .i8 0x100#64)])
      addZeroCasesCode (LeanNative.Transform.WordPeephole.peepholeCode [] 3 addZeroCasesCode).1 := by
  intro hR
  have hRef : OmniEval {} [(0, .word .i8 0x100#64)] [] {} addZeroCasesCode (fun _ _ => True) :=
    .letLit (.letOp rfl rfl (.cases rfl rfl (.ret rfl rfl trivial)))
  have hOpt := hR [] _ {} _ rfl (fun _ _ _ _ _ _ => trivial) hRef
  rw [addZeroCases_peephole] at hOpt
  cases hOpt with
  | letLit hk =>
    cases hk with
    | letOp hA hO hk =>
      cases hA; cases hO
      cases hk with
      | cases hS hM hb =>
        cases hS; cases hM
        cases hb

theorem unnormalized_word : ¬ ValNorm (.word .i8 0x100#64) := by
  simp only [ValNorm]; decide

end LeanNative.Proofs.Passes.ValNorm
