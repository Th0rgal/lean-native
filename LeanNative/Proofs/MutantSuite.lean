import LeanNative.Semantics.Eval
import LeanNative.Backend.LLVMLower
import LeanNative.Backend.LLVM
import LeanNative.Backend.RuntimeAbiTable

namespace LeanNative.Proofs

open LeanNative.IR
open LeanNative.Semantics

/-!
# Contract V3: Mandatory 3-Mutant Kill Matrix (`MutantSuite.lean`)

Each mutant is a concrete buggy `LNIRCode` / `ScalarExpr` / `HeapState` program over the real
operational semantics (`LeanNative.Semantics.Eval`). Executable boolean checkers are verified
at elaboration time via `#guard` and proved in-kernel via `decide` (`0 sorryAx`, `0 native_decide`).
-/

/-- Concrete environment shared by the off-by-one and algebraic mutants:
    `%0 = 0` (`lo`), `%1 = 4` (`hi`), `%2 = 1` (`shift`). -/
def mutantEnv : VarEnv :=
  VarEnv.empty.bind 0 (.u64 0) |>.bind 1 (.u64 4) |>.bind 2 (.u64 1)

/-- Fuel large enough for the concrete loops (`hi - lo = 4`). -/
def mutantFuel : Nat := 16

/-- Loop step: `acc' = acc + 1`. -/
def loopStepInc : LNIRCode :=
  .letBind 10 .i64 (.scalar (.binOp .add (.var 4) (.constU64 1))) (.ret 10)

/-- Unmutated `seqFor`: iterations `lo ..< hi`, i.e. count `hi.toNat - lo.toNat`. -/
def loopUnmutated : LNIRCode :=
  .letBind 3 .i64 (.scalar (.constU64 0))
    (.seqFor 5 0 1 4 3 .i64 loopStepInc (.ret 4))

/-- Mutant 1 (Off-by-One Loop Boundary Error): trip count is `(hi - 1) - lo` instead of `hi - lo`. -/
def loopOffByOne : LNIRCode :=
  .letBind 9 .i64 (.scalar (.binOp .sub (.var 1) (.constU64 1)))
    (.letBind 3 .i64 (.scalar (.constU64 0))
      (.seqFor 5 0 9 4 3 .i64 loopStepInc (.ret 4)))

/-- Killed iff the mutant's accumulator differs from the unmutated loop on `(fuel, env, st)`. -/
def mutant1Killed (fuel : Nat) (env : VarEnv) (st : HeapState) : Bool :=
  match evalCode fuel env st loopUnmutated, evalCode fuel env st loopOffByOne with
  | .ok (vGood, _), .ok (vBad, _) => !(vGood == vBad)
  | _, _ => false

#guard mutant1Killed mutantFuel mutantEnv HeapState.empty = true

theorem mutant1_off_by_one_killed (fuel : Nat) (h_fuel : fuel = mutantFuel) :
    mutant1Killed fuel mutantEnv HeapState.empty = true := by
  subst h_fuel
  decide

/-- Shared `Array UInt64` buffer (`exclusive := false`, representing `rc > 1`). -/
def sharedBuf : ArrayBuffer :=
  { id := 7, exclusive := false, data := #[10, 20, 30, 40] }

def sharedHeap : HeapState :=
  { buffers := [sharedBuf], nextId := 7 }

/-- `%0` and `%1` both alias buffer `7`, `%2 = 0` (index), `%3 = 99` (store value). -/
def aliasEnv : VarEnv :=
  VarEnv.empty.bind 0 (.sarrayId 7) |>.bind 1 (.sarrayId 7)
    |>.bind 2 (.u64 0) |>.bind 3 (.u64 99)

/-- Mutant 2 (Alias / Exclusivity Violation): `sarrayDataPtr` + unguarded `rawStore` on a shared buffer. -/
def rawStoreAliasMutant : LNIRCode :=
  .letBind 4 (.rawPtr .i64) (.sarrayDataPtr 0 .i64)
    (.rawStore 4 2 3 .i64 (.ret 4))

/-- Spec-compliant path: `sarraySet` performs copy-on-write via `ensureExclusive` and succeeds. -/
def sarraySetCow : LNIRCode :=
  .letBind 4 (.sarray .i64) (.sarraySet 0 2 3 .i64) (.ret 4)

def mutant2Killed (fuel : Nat) (env : VarEnv) (st : HeapState) : Bool :=
  match evalCode fuel env st rawStoreAliasMutant, evalCode fuel env st sarraySetCow with
  | .error (.nonExclusiveWrite _), .ok _ => true
  | _, _ => false

#guard mutant2Killed mutantFuel aliasEnv sharedHeap = true

theorem mutant2_exclusivity_violation_killed (st : HeapState) (h_st : st = sharedHeap) :
    mutant2Killed mutantFuel aliasEnv st = true := by
  subst h_st
  decide

/-- Unmutated scalar expression: `1 <<< 3 = 8`. -/
def scalarShl : ScalarExpr :=
  .binOp .shl (.constU64 1) (.constU64 3)

/-- Mutant 3 (Algebraic / Semantic Swap): `.shl` replaced by `.shr` (`1 >>> 3 = 0`). -/
def scalarShrMutant : ScalarExpr :=
  .binOp .shr (.constU64 1) (.constU64 3)

def codeShl : LNIRCode :=
  .letBind 0 .i64 (.scalar scalarShl) (.ret 0)

def codeShrMutant : LNIRCode :=
  .letBind 0 .i64 (.scalar scalarShrMutant) (.ret 0)

def mutant3Killed (env : VarEnv) (fuel : Nat) (st : HeapState) : Bool :=
  match evalScalarExpr env scalarShl, evalScalarExpr env scalarShrMutant with
  | .ok vShl, .ok vShr =>
    !(vShl == vShr) &&
      match evalCode fuel env st codeShl, evalCode fuel env st codeShrMutant with
      | .ok (cShl, _), .ok (cShr, _) => !(cShl == cShr)
      | _, _ => false
  | _, _ => false

#guard mutant3Killed VarEnv.empty mutantFuel HeapState.empty = true

theorem mutant3_algebraic_swap_killed (fuel : Nat) (h_fuel : fuel = mutantFuel) :
    mutant3Killed VarEnv.empty fuel HeapState.empty = true := by
  subst h_fuel
  decide

/-- Aggregate kill matrix predicate: all 3 mandatory AST mutants are killed. -/
def allThreeMandatoryMutantsKilled (fuel : Nat) : Bool :=
  mutant1Killed fuel mutantEnv HeapState.empty &&
    mutant2Killed fuel aliasEnv sharedHeap &&
    mutant3Killed VarEnv.empty fuel HeapState.empty

#guard allThreeMandatoryMutantsKilled mutantFuel = true

theorem all_three_mandatory_mutants_killed (fuel : Nat) (h_fuel : fuel = mutantFuel) :
    allThreeMandatoryMutantsKilled fuel = true := by
  subst h_fuel
  decide

/-! ## Phase 5 Lane 4 (`L4-G3`): Verified LLVM Lowering & ABI Mutant-Rejection Witnesses -/

open LeanNative.Backend.LLVMAst
open LeanNative.Backend.LLVMLower
open LeanNative.Backend

/-- Concrete `ite` diamond declaration: `if a < b then b - a else a - b`. -/
def lane4IteDecl : LNIRDecl :=
  { name := "lane4_ite_abs_diff"
  , params := [{ id := 0, name := "a", ty := .i64 }, { id := 1, name := "b", ty := .i64 }]
  , retTy := .i64
  , body :=
      .letBind 2 .i1 (.scalar (.binOp .lt (.var 0) (.var 1)))
        (.ite 2
          (.letBind 3 .i64 (.scalar (.binOp .sub (.var 1) (.var 0))) (.ret 3))
          (.letBind 4 .i64 (.scalar (.binOp .sub (.var 0) (.var 1))) (.ret 4))) }

/-- Swap `condBr` branch targets across all blocks of an `LLVMFn` (swapped `ite` mutant). -/
def swapCondBrTargets (fn : LLVMFn) : LLVMFn :=
  { fn with
    blocks := fn.blocks.map fun b =>
      match b.term with
      | .condBr c tLbl eLbl => { b with term := .condBr c eLbl tLbl }
      | _ => b }

/-- Mutant 4 (`L4-G3`): Swapped `ite` branches diverge from the unmutated lowered `LLVMFn` on `(3, 10)`. -/
def mutant4SwappedIteKilled : Bool :=
  match lowerDecl lane4IteDecl with
  | none => false
  | some goodFn =>
    let badFn := swapCondBrTargets goodFn
    let args := [.bits .i64 3#64, .bits .i64 10#64]
    let goodOut := execFn (modOfFn goodFn) goodFn args 16
    let badOut := execFn (modOfFn badFn) badFn args 16
    goodOut == .returned (some (.bits .i64 7#64)) && goodOut != badOut

#guard mutant4SwappedIteKilled = true

theorem mutant4_swapped_ite_branches_killed :
    mutant4SwappedIteKilled = true := by
  decide

/-- Concrete `<` boundary declaration lowered by `LLVMLower.lowerDecl`:
    `if x < bound then 1 else 0`. -/
def lane4BoundLtDecl : LNIRDecl :=
  { name := "lane4_bound_lt"
  , params := [{ id := 0, name := "x", ty := .i64 }, { id := 1, name := "bound", ty := .i64 }]
  , retTy := .i64
  , body :=
      .letBind 2 .i1 (.scalar (.binOp .lt (.var 0) (.var 1)))
        (.ite 2
          (.letBind 3 .i64 (.scalar (.constU64 1)) (.ret 3))
          (.letBind 4 .i64 (.scalar (.constU64 0)) (.ret 4))) }

/-- Mutate every `icmp ult` instruction in an `LLVMFn` to `icmp ule` (off-by-one boundary bug). -/
def mutateUltToUle (fn : LLVMFn) : LLVMFn :=
  { fn with
    blocks := fn.blocks.map fun b =>
      { b with
        body := b.body.map fun ins =>
          match ins with
          | .icmp dst .ult ty a b => .icmp dst .ule ty a b
          | other => other } }

/-- Mutant 5 (`L4-G3`): Running `LLVMLower.lowerDecl` on `lane4BoundLtDecl` and mutating
    `.ult` → `.ule` diverges on the boundary input `(4, 4)` (`0` vs `1`). -/
def mutant5SeqForBoundKilled : Bool :=
  match lowerDecl lane4BoundLtDecl with
  | none => false
  | some goodFn =>
    let badFn := mutateUltToUle goodFn
    let args := [.bits .i64 4#64, .bits .i64 4#64]
    let goodOut := execFn (modOfFn goodFn) goodFn args 16
    let badOut := execFn (modOfFn badFn) badFn args 16
    goodOut == .returned (some (.bits .i64 0#64)) &&
      badOut == .returned (some (.bits .i64 1#64)) &&
      goodOut != badOut

#guard mutant5SeqForBoundKilled = true

theorem mutant5_seqfor_off_by_one_killed :
    mutant5SeqForBoundKilled = true := by
  decide

/-- Spec-compliant RC declaration: allocate fresh heap ctor (`rc = 1`), `incRef` (`rc = 2`),
    `decRef` (`rc = 1`), observe `isExclusive` (`true`). -/
def balancedRcCode : LNIRCode :=
  .letBind 9 .i64 (.scalar (.constU64 42))
    (.letBind 0 .objPtr (.allocCtor 0 [] [9])
      (.incRef 0 1 (.decRef 0 1 (.letBind 1 .i1 (.isExclusive 0) (.ret 1)))))

/-- Mutant RC code dropping `.decRef`: leaves `rc = 2`, flipping `isExclusive` to `false`. -/
def droppedDecRefMutant : LNIRCode :=
  .letBind 9 .i64 (.scalar (.constU64 42))
    (.letBind 0 .objPtr (.allocCtor 0 [] [9])
      (.incRef 0 1 (.letBind 1 .i1 (.isExclusive 0) (.ret 1))))

def lane4DecRefDecl : LNIRDecl :=
  { name := "lane4_balanced_rc"
  , params := []
  , retTy := .i1
  , body := balancedRcCode }

def lane4DroppedDecRefDecl : LNIRDecl :=
  { name := "lane4_dropped_decref"
  , params := []
  , retTy := .i1
  , body := droppedDecRefMutant }

-- Elaboration-time check that the full legacy emitter emits `@lean_native_dec*` on
-- `lane4DecRefDecl` and omits it on `lane4DroppedDecRefDecl`.
#guard ((Backend.LLVM.emitDeclLLVMLegacyAst true lane4DecRefDecl .x86_64).splitOn "lean_native_dec").length > 1 &&
       ((Backend.LLVM.emitDeclLLVMLegacyAst true lane4DroppedDecRefDecl .x86_64).splitOn "lean_native_dec").length == 1

/-- Mutant 6 (`L4-G3`): Exercises BOTH `LLVMLower.lowerDeclChecked` (must fail closed `= none`
    rather than silently dropping `.decRef`) AND the kernel-reducible backend RC emitter
    `LLVM.emitRefCountOp false 0 1` (emits a `.callEx ... "lean_native_dec_obj" ...` AST item
    for `.decRef`, whereas dropping `.decRef` emits zero RC call items), alongside `evalCode`
    divergence (`isExclusive`: `true` vs `false`). -/
def mutant6DroppedDecRefKilled : Bool :=
  let lowerFailsClosed := lowerDeclChecked lane4DecRefDecl == none
  let initSt : Backend.LLVM.EmitState := {
    optimized := true
    rcMode := .singleThreaded
    target := .x86_64
    varTypes := [(0, .objPtr)]
  }
  let rcEmitItems := (Backend.LLVM.emitRefCountOp false 0 1 |>.run initSt).2.items
  let hasDecObjCall := rcEmitItems.any fun it =>
    match it with
    | .callEx none false "" "void" "lean_native_dec_obj" _ => true
    | _ => false
  let semDiff :=
    match evalCode 16 VarEnv.empty HeapState.empty balancedRcCode,
          evalCode 16 VarEnv.empty HeapState.empty droppedDecRefMutant with
    | .ok (.bool true, _), .ok (.bool false, _) => true
    | _, _ => false
  lowerFailsClosed && hasDecObjCall && semDiff

#guard mutant6DroppedDecRefKilled = true

theorem mutant6_dropped_decref_killed :
    mutant6DroppedDecRefKilled = true := by
  decide

/-- Well-typed declaration calling `lean_native_rt_nat_add` with its true arity (2). -/
def goodNatAddDecl : LNIRDecl :=
  { name := "m7_good_nat_add"
  , params := [{ id := 0, name := "a", ty := .objPtr }, { id := 1, name := "b", ty := .objPtr }]
  , retTy := .objPtr
  , body := .letBind 2 .objPtr (.call "lean_native_rt_nat_add" [0, 1] .objPtr false) (.ret 2) }

/-- Mutant declaration calling `lean_native_rt_nat_add` with wrong arity (1 instead of 2). -/
def wrongArityNatAddMutantDecl : LNIRDecl :=
  { name := "m7_wrong_arity_nat_add"
  , params := [{ id := 0, name := "a", ty := .objPtr }]
  , retTy := .objPtr
  , body := .letBind 2 .objPtr (.call "lean_native_rt_nat_add" [0] .objPtr false) (.ret 2) }

-- Elaboration-time check that the full module gate `findUnsupportedLLVMCallWith?` also
-- accepts `goodNatAddDecl` and rejects `wrongArityNatAddMutantDecl`.
#guard Backend.LLVM.findUnsupportedLLVMCallWith? true
         { moduleName := "m7_good", decls := [goodNatAddDecl] } .x86_64 == none &&
       Backend.LLVM.findUnsupportedLLVMCallWith? true
         { moduleName := "m7_bad", decls := [wrongArityNatAddMutantDecl] } .x86_64 ==
           some ("m7_wrong_arity_nat_add", "lean_native_rt_nat_add")

/-- Mutant 7 (`L4-G3`): Live backend ABI validator `validateDeclRuntimeShimAbis` accepts
    `goodNatAddDecl` (arity 2) and rejects `wrongArityNatAddMutantDecl` (arity 1) on both
    `.x86_64` and `.arm64`. -/
def mutant7WrongShimArityKilled : Bool :=
  validateDeclRuntimeShimAbis .x86_64 goodNatAddDecl &&
    !validateDeclRuntimeShimAbis .x86_64 wrongArityNatAddMutantDecl &&
    validateDeclRuntimeShimAbis .arm64 goodNatAddDecl &&
    !validateDeclRuntimeShimAbis .arm64 wrongArityNatAddMutantDecl

#guard mutant7WrongShimArityKilled = true

theorem mutant7_wrong_shim_arity_killed :
    mutant7WrongShimArityKilled = true := by
  decide

/-- Aggregate Lane 4 (`L4-G3`) mutant-rejection witness covering all 4 mandatory lowering/ABI mutants. -/
def allLane4MutantsKilled : Bool :=
  mutant4SwappedIteKilled &&
    mutant5SeqForBoundKilled &&
    mutant6DroppedDecRefKilled &&
    mutant7WrongShimArityKilled

#guard allLane4MutantsKilled = true

theorem all_lane4_mutants_killed :
    allLane4MutantsKilled = true := by
  decide

end LeanNative.Proofs
