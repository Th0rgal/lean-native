import LeanNative.IR.LCNFIngest

/-!
# Track C: `ResetDisciplined`, the checked `reset` timing discipline (`IngestRelReset`)

Fallback (a) of the brief §4, narrowed. `IngestRelHeap.cex_window_observable` shows that the
release Lean performs at `reset` is observable through any reference-count read (`isShared`, a
nested `reset`, the `rc == 1` test of another `reuse`, or a call that may do one of these) placed
between `reset` and the token's consumer. So the predicate below demands, for every
`let tok := reset n x; k`:

* `k` is a straight-line run of heap-free `let`s (literals, `erased`, scalar primitive `fap`s), none
  mentioning `tok` or rebinding it, that ends in the consumer of `tok`;
* the consumer is `let _ := reuse tok c … args` with `c.size = n = args.size` and `args` not
  mentioning `tok` or `x`, or `dec tok 1` (`del` is outside the `LCNFEval` fragment:
  `lean_del_object` does not decrement the fields);
* `tok` is dead after its consumer.

Under it, `IngestRelLCNF.reset_reuse_lcnf` closes the gap with heap equality (with the dynamic
side conditions stated there).
`ResetDisciplined` is fuel-bounded and conservative: out of fuel it answers `false`.
-/

namespace LeanNative.Proofs.Ingest

open Lean
open Lean.Compiler.LCNF (Code LetValue Arg)
open LeanNative.IR.LCNFIngest

/-- `fv` occurs in the argument. -/
def argMentions (fv : FVarId) : Arg .impure → Bool
  | .fvar y => y == fv
  | _ => false

/-- `fv` occurs in the let value (pure-only constructors cannot occur at `.impure`). -/
def letValueMentions (fv : FVarId) : LetValue .impure → Bool
  | .fvar y args => y == fv || args.toList.any (argMentions fv)
  | .ctor _ args _ | .fap _ args _ | .pap _ args _ => args.toList.any (argMentions fv)
  | .oproj _ y _ | .uproj _ y _ | .sproj _ _ y _ | .box _ y _ | .unbox y _ | .isShared y _
  | .reset _ y _ => y == fv
  | .reuse y _ _ args _ => y == fv || args.toList.any (argMentions fv)
  | _ => false

/-- `fv` occurs anywhere in `code` (shadowing ignored; `true` when out of fuel). -/
def codeMentions (fv : FVarId) : Nat → Code .impure → Bool
  | 0, _ => true
  | fuel + 1, code =>
    match code with
    | .let d k => d.fvarId == fv || letValueMentions fv d.value || codeMentions fv fuel k
    | .jp (.mk _ _ _ _ b) k => codeMentions fv fuel b || codeMentions fv fuel k
    | .jmp _ args => args.toList.any (argMentions fv)
    | .cases (.mk _ _ d alts) => d == fv || alts.toList.any fun alt => codeMentions fv fuel alt.getCode
    | .return y => y == fv
    | .unreach _ => false
    | .oset y _ a k => y == fv || argMentions fv a || codeMentions fv fuel k
    | .uset y _ z k | .sset y _ _ z _ k => y == fv || z == fv || codeMentions fv fuel k
    | .setTag y _ k | .inc y _ _ _ k | .dec y _ _ _ _ k | .del y k => y == fv || codeMentions fv fuel k
    | _ => true

/-- Let values that touch neither the heap nor any reference count. -/
def heapFreeLetValue : LetValue .impure → Bool
  | .lit (.str _) => false
  | .lit _ | .erased => true
  | .fap fn _ _ => (matchScalarPrimOp? fn).isSome
  | _ => false

/-- The window after `let tok := reset n x`: heap-free lets, then the consumer of `tok`. -/
def resetWindowOK (tok x : FVarId) (n : Nat) : Nat → Code .impure → Bool
  | 0, _ => false
  | fuel + 1, code =>
    match code with
    | .let d k =>
      match d.value with
      | .reuse slot info _ args _ =>
        slot == tok && info.size == n && args.size == n && !args.toList.any (argMentions tok) && !args.toList.any (argMentions x) &&
          d.fvarId != tok && !codeMentions tok fuel k
      | v => heapFreeLetValue v && !letValueMentions tok v && d.fvarId != tok &&
          resetWindowOK tok x n fuel k
    | .dec y m _ _ _ k => y == tok && m == 1 && !codeMentions tok fuel k
    | _ => false

/-- Every `reset` in `code` is followed by a disciplined window (checked, fuel-bounded). -/
def ResetDisciplined : Nat → Code .impure → Bool
  | 0, _ => false
  | fuel + 1, code =>
    match code with
    | .let d k =>
      (match d.value with
       | .reset n x _ => resetWindowOK d.fvarId x n fuel k
       | _ => true) && ResetDisciplined fuel k
    | .jp (.mk _ _ _ _ b) k => ResetDisciplined fuel b && ResetDisciplined fuel k
    | .cases (.mk _ _ _ alts) => alts.toList.all fun alt => ResetDisciplined fuel alt.getCode
    | .oset _ _ _ k | .uset _ _ _ k | .sset _ _ _ _ _ k | .setTag _ _ k | .inc _ _ _ _ k
    | .dec _ _ _ _ _ k | .del _ k => ResetDisciplined fuel k
    | .jmp _ _ | .return _ | .unreach _ => true
    | _ => false

/-! ## Positive witness and refuted mutant -/

private def fx : FVarId := ⟨`x⟩
private def fw : FVarId := ⟨`w⟩
private def fc : FVarId := ⟨`c⟩
private def fs : FVarId := ⟨`s⟩
private def fr : FVarId := ⟨`r⟩
private def consInfo : Lean.Compiler.LCNF.CtorInfo :=
  { name := `List.cons, cidx := 1, size := 2, usize := 0, ssize := 0 }

/-- `let w := reset[2] x; let r := reuse w (cons c c); return r`. -/
def resetWitness : Code .impure :=
  .let { fvarId := fw, binderName := `w, type := .const `obj [], value := .reset 2 fx }
    (.let { fvarId := fr, binderName := `r, type := .const `obj [],
            value := .reuse fw consInfo false #[.fvar fc, .fvar fc] }
      (.return fr))

/-- The mutant puts `isShared c` (a reference-count read) between `reset` and `reuse`. -/
def resetMutant : Code .impure :=
  .let { fvarId := fw, binderName := `w, type := .const `obj [], value := .reset 2 fx }
    (.let { fvarId := fs, binderName := `s, type := .const `UInt8 [], value := .isShared fc }
      (.let { fvarId := fr, binderName := `r, type := .const `obj [],
              value := .reuse fw consInfo false #[.fvar fc, .fvar fc] }
        (.return fr)))

theorem resetWitness_disciplined : ResetDisciplined 8 resetWitness = true := by decide

theorem resetMutant_rejected : ResetDisciplined 8 resetMutant = false := by decide

end LeanNative.Proofs.Ingest
