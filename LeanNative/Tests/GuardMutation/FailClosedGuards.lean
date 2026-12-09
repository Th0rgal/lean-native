import LeanNative.IR.LCNFIngest
import LeanNative.Backend.RuntimeAbi
import LeanNative.Backend.VeIRValidator
import LeanNative.Lint.TrustedGate

/-!
# Fail-Closed Guard Refutation Fixture (`LeanNative.Tests.GuardMutation.FailClosedGuards`)

Compile-time `#guard` witnesses pinning every fail-closed guard targeted by
`scripts/check_guard_mutation.py`: each single-guard mutant in its catalog must make at least one
`#guard` below fail, so removing or weakening a guard can never land silently.

Imports only the four boundary modules so a mutated module recompiles in isolation in a temp dir.
Forbidden-token probes are assembled by string concatenation so this file itself stays token-clean.
-/

namespace LeanNative.Tests.GuardMutation.FailClosedGuards

open LeanNative.IR.LCNFIngest
open LeanNative.Backend.LLVMAst
open LeanNative.Backend.RuntimeAbi
open LeanNative.Backend.VeIRValidator
open LeanNative.Lint.TrustedGate

def rejects {α : Type} : Except String α → Bool
  | .error _ => true
  | .ok _ => false

/-! ## `LCNFIngest`: `Float`/`Float32`, policy-excluded declarations, large `Nat` literals -/

#guard rejects (classifyImpureType? (Lean.mkConst `Float))
#guard rejects (classifyImpureType? (Lean.mkConst `Float32))
#guard !rejects (classifyImpureType? (Lean.mkConst `UInt64))

/-- `def k : Nat := n` as a real impure LCNF declaration (`policyOk` toggles the policy flag). -/
def natLitDecl (n : Nat) (policyOk : Bool := true) : Lean.Compiler.LCNF.Decl .impure :=
  let fvK : Lean.FVarId := { name := `k0 }
  let natTy := Lean.mkConst `Nat
  { toSignature := { name := `k, levelParams := [], type := natTy, params := #[], safe := policyOk }
    value := .code (.let { fvarId := fvK, binderName := `k, type := natTy, value := .lit (.nat n) }
      (.return fvK))
    recursive := false
    inlineAttr? := none }

#guard !rejects (lowerImpureDecl (natLitDecl 7))
#guard rejects (lowerImpureDecl (natLitDecl 7 (policyOk := false)))
#guard !rejects (lowerImpureDecl (natLitDecl (2 ^ 31 - 1)))
#guard rejects (lowerImpureDecl (natLitDecl (2 ^ 31)))
#guard rejects (lowerImpureDecl (natLitDecl (2 ^ 64)))

/-! ## `RuntimeAbi`: arity, parameter type, return type, unregistered symbol -/

#guard validateRuntimeShimCall "lean_native_rt_ctor_get" [.ptr 0, .int .i32] (.ptr 0)
#guard !validateRuntimeShimCall "lean_native_rt_ctor_get" [.ptr 0] (.ptr 0)
#guard !validateRuntimeShimCall "lean_native_rt_ctor_get" [.ptr 0, .int .i32, .int .i32] (.ptr 0)
#guard !validateRuntimeShimCall "lean_native_rt_ctor_get" [.ptr 0, .int .i64] (.ptr 0)
#guard !validateRuntimeShimCall "lean_native_rt_ctor_get" [.ptr 0, .int .i32] (.int .i64)
#guard !validateRuntimeShimCall "lean_native_rt_not_registered" [.ptr 0] (.ptr 0)

/-! ## `VeIRValidator`: overshift poison, poison propagation, division/remainder by zero -/

def env0 : VeIREnv := [("a", .bits .i64 5#64), ("b", .bits .i8 3#64), ("p", .poison)]

/-- Result bound to `d` after one step (`none` = fail-closed immediate UB). -/
def out (ins : LLVMInstr) : Option VeIRWord :=
  (stepVeIRInstr env0 ins).bind (lookupVeIR? · "d")

def c64 (n : Nat) : Operand := .constInt .i64 (BitVec.ofNat 64 n)
def c8 (n : Nat) : Operand := .constInt .i8 (BitVec.ofNat 8 n)

#guard out (.shl "d" .none .i64 (.reg "a") (c64 1)) == some (.bits .i64 10#64)
#guard out (.shl "d" .none .i64 (.reg "a") (c64 64)) == some .poison
#guard out (.shl "d" .none .i8 (.reg "b") (c8 8)) == some .poison
#guard out (.lshr "d" false .i64 (.reg "a") (c64 64)) == some .poison
#guard out (.ashr "d" false .i64 (.reg "a") (c64 64)) == some .poison
#guard out (.add "d" .none .i64 (.reg "p") (c64 1)) == some .poison
#guard out (.add "d" .none .i64 (c64 1) (.reg "p")) == some .poison
#guard out (.add "d" .none .i64 .poison (.reg "a")) == some .poison
#guard out (.add "d" .none .i64 (.reg "a") .poison) == some .poison
#guard out (.udiv "d" false .i64 (.reg "a") (c64 5)) == some (.bits .i64 1#64)
#guard out (.udiv "d" false .i64 (.reg "a") (c64 0)) == none
#guard out (.udiv "d" false .i64 (.reg "a") (.reg "p")) == none
#guard out (.urem "d" .i64 (.reg "a") (c64 0)) == none
#guard out (.urem "d" .i64 (.reg "a") (.reg "p")) == none

/-! ## `Lint/TrustedGate`: placeholder-proof, forbidden-TCB, `trusted` markers, `layering` -/

/-- Rule id of the placeholder-proof gate, spelled indirectly to keep this file token-clean. -/
def placeholderRule : String := "no-" ++ "so" ++ "rry"

def findingRules (code : String) : List String :=
  (scanLeanCode "X.lean" code).1.map (·.rule)

def markerTokens (code : String) : List String :=
  (scanLeanCode "X.lean" code).2.map (·.2)

#guard findingRules "theorem t : 1 = 1 := rfl" == []
#guard findingRules ("theorem t : False := " ++ "so" ++ "rry") == [placeholderRule]
#guard findingRules ("theorem t : False := " ++ "so" ++ "rryAx _ false") == [placeholderRule]
#guard findingRules ("example : 2 = 2 := by " ++ "native" ++ "_decide") == ["no-forbidden-tcb"]
#guard findingRules ("#check Lean." ++ "ofReduce" ++ "Bool") == ["no-forbidden-tcb"]
#guard findingRules ("#check Lean." ++ "trust" ++ "Compiler") == ["no-forbidden-tcb"]
#guard markerTokens ("un" ++ "safe def f : Nat := 0") == ["un" ++ "safe"]
#guard markerTokens ("par" ++ "tial def f : Nat := 0") == ["par" ++ "tial"]
#guard markerTokens ("op" ++ "aque c : Nat") == ["op" ++ "aque"]
#guard markerTokens ("example : 1 = 1 := by " ++ "bv" ++ "_decide") == ["bv" ++ "_decide"]

def layeringHits (path imp : String) : Nat :=
  (checkCoreLayering path s!"import {imp}\n").length

#guard layeringHits "LeanNative/IR/LCNFIngest.lean" "LeanNative.IR.LNIR0" == 0
#guard layeringHits "LeanNative/IR/LCNFIngest.lean" "LeanNative.Proofs.WP" == 1
#guard layeringHits "LeanNative/Backend/Foo.lean" "LeanNative.Semantics.OmniEval" == 1
#guard layeringHits "LeanNative/Lint/Foo.lean" "LeanNative.Tests.Wave1BTests" == 1
#guard layeringHits "LeanNative/Driver/Foo.lean" "LeanNative.CUDA.Kernel" == 1
#guard layeringHits "LeanNative/Tests/Foo.lean" "LeanNative.Proofs.WP" == 0

end LeanNative.Tests.GuardMutation.FailClosedGuards
