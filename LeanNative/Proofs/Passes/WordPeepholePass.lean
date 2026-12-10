import LeanNative.Proofs.Passes.WordPeepholeSim
import LeanNative.Proofs.Passes.ModRefines

/-!
# WordPeephole is `PassSound` on normalized inputs (`LeanNative.Proofs.Passes.WordPeepholePass`)

* `wpAdm`: the admitted call configurations are exactly those whose environment and heap hold
  only normalized words (`EnvNorm env ∧ HeapNorm h`). This is the explicit fragment
  restriction of the pass theorem.
* `wordPeephole_passSound`: for every external oracle that returns normalized results
  (`ExtNorm`), `WordPeephole.runModule` is `PassSound ext wpAdm (fun _ => True)`. Every
  declaration of the optimized module is `runDecl d` for the reference `d`, with the same
  parameters, and its body refines `d.body` (`peepholeCode_sim` at `B = nv = d.maxVar + 1`).
* `wordPeephole_not_passSound_unnormalized` (proven rejection): without the normalization
  restriction the pass is **not** sound. The smallest counterexample is the one-declaration
  module whose body is `addZeroCasesCode` (`y := x + 0; cases y of 0 => ret y`) with input
  `x = .word .i8 0x100`: the reference returns, the rewritten `y := copy x` misses the literal
  alternative and reaches `unreachable`.
* `wordPeephole_passSound_witness`: the hypotheses are satisfiable (the oracle with no
  external results is normalizing).
-/

namespace LeanNative.Proofs.Passes.WordPeepholePass

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Semantics
open LeanNative.Transform.WordPeephole
open LeanNative.Proofs.Passes.WordPeepholeRules
open LeanNative.Proofs.Passes.WordPeepholeSim
open LeanNative.Proofs.Passes.ValNorm
open LeanNative.Proofs.Passes.ModRefines

/-- Admitted call configurations for `WordPeephole`: normalized environment and heap. -/
def wpAdm : DeclAdmitted := fun _ _ _ env h => EnvNorm env ∧ HeapNorm h

/-- **WordPeephole pass soundness** on normalized inputs, for a normalizing oracle. -/
theorem wordPeephole_passSound {ext : ExtOracle} (hExt : ∀ m, ExtNorm (progOf ext m)) :
    PassSound ext wpAdm (fun _ => True) LeanNative.Transform.WordPeephole.runModule := by
  intro m _
  refine ⟨trivial, ?_⟩
  intro fn d hd
  refine ⟨runDecl d, find_runDecl hd, rfl, ?_⟩
  rintro roots env h Q ⟨hN, hH⟩ _ hE
  exact peepholeCode_sim (progR := progOf ext m) (progO := progOf ext (runModule m)) rfl rfl
    (hExt _) hE [] (d.maxVar + 1) (d.maxVar + 1) env [] (body_lt_maxVar d) (Nat.le_refl _)
    (fun _ _ => rfl) (factsSound_nil _) hN hH (by simp [JpsRel])

/-- The oracle without external results satisfies the oracle hypothesis. -/
theorem extNorm_false (m : Module) : ExtNorm (progOf (fun _ _ _ _ => False) m) :=
  fun _ _ _ _ hF _ _ => hF

/-- Non-vacuity of the hypotheses: an instance of `wordPeephole_passSound`. -/
theorem wordPeephole_passSound_witness :
    PassSound (fun _ _ _ _ => False) wpAdm (fun _ => True)
      LeanNative.Transform.WordPeephole.runModule :=
  wordPeephole_passSound extNorm_false

/-! ## Proven rejection of the unrestricted statement -/

/-- The declaration `f () := addZeroCasesCode`. -/
def addZeroDecl : Decl := { name := "f", params := [], retTy := .scalar .i8, body := addZeroCasesCode }

/-- One declaration whose body is `addZeroCasesCode`. -/
def addZeroModule : Module := { moduleName := "addZero", decls := [addZeroDecl] }

/-- Without normalized inputs `WordPeephole` is not `PassSound`: admitting the single
    unnormalized input `x = .word .i8 0x100` already breaks `ModRefines` on `addZeroModule`. -/
theorem wordPeephole_not_passSound_unnormalized (ext : ExtOracle) :
    ¬ PassSound ext (fun _ _ _ env _ => env = [(0, .word .i8 0x100#64)]) (fun _ => True)
      LeanNative.Transform.WordPeephole.runModule := by
  intro hP
  obtain ⟨-, hR⟩ := hP addZeroModule trivial
  obtain ⟨d', hd', -, hRef⟩ := hR "f" _ rfl
  have hd'eq : d' = runDecl addZeroDecl := by
    have := find_runDecl (decls := addZeroModule.decls) (fn := "f") rfl
    rw [show (runModule addZeroModule).decls = addZeroModule.decls.map runDecl from rfl, this] at hd'
    exact (Option.some.inj hd').symm
  subst hd'eq
  have hE : OmniEval (progOf ext addZeroModule) [(0, .word .i8 0x100#64)] [] {} addZeroCasesCode
      (fun _ _ => True) :=
    .letLit (.letOp rfl rfl (.cases rfl rfl (.ret rfl rfl trivial)))
  have hOpt := hRef [] _ {} _ rfl (fun _ _ _ _ _ _ => trivial) hE
  have hbody : (runDecl addZeroDecl).body = (peepholeCode [] 3 addZeroCasesCode).1 := rfl
  rw [hbody, addZeroCases_peephole] at hOpt
  cases hOpt with
  | letLit hk =>
    cases hk with
    | letOp hA hO hk =>
      cases hA; cases hO
      cases hk with
      | cases hS hM hb =>
        cases hS; cases hM
        cases hb

end LeanNative.Proofs.Passes.WordPeepholePass
