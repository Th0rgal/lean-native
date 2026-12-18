import Lean
import LeanNative
import LeanNative.Transform.Pipeline
import LeanNative.Driver.Optimize

/-!
# Kernel-Checked Stage-1/2 Certificate Regression Suite (`LeanNative.Tests.OptimizeKernelCertTests`)

`lean-native optimize` must emit Stage-1 `@[csimp]` and Stage-2 `_lnir_veir_cert` proofs that a
trust-restricted `turbo-lean` materializes: no `bv_decide` / `native_decide` / `ofReduceBool`, and
every theorem depends only on `propext`, `Classical.choice` and `Quot.sound`.

1. A corpus with one cone per `WordPeephole` / `DagLand` rewrite (on parameters and on compound
   operands, with constant folds, CSE, call inlining, and 1- and 3-parameter cones) goes through the
   real `proposeDagModule` + `optimizeModuleCore` + `fastCheckDeclPair` path; every cone is a
   certificate candidate and `emitSplitArtifacts` certifies all of them.
2. Both files are checked again in-process after standalone Lean accepts them: zero errors, one
   theorem per cone, and every theorem's axioms are among the three standard ones.
3. Endpoint mutations: adding `1` to the result of every `_opt` (resp. `_ref`) endpoint makes every
   cone's proof fail, so the proofs are not vacuous.
-/

namespace LeanNative.Tests.OptimizeKernelCert

open Lean Elab
open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Transform
open LeanNative.Backend.FastCheck
open LeanNative.Driver.Optimize

abbrev i64 : LNIRType := .scalar .i64

def lit (dst v : Nat) (k : Code) : Code := .letLit dst i64 (.word .i64 (BitVec.ofNat 64 v)) k
def op (dst : Nat) (o : PrimOp) (args : List Nat) (k : Code) : Code := .letOp dst i64 o args k

def cone (name : String) (body : Code) (arity : Nat := 2) : Decl :=
  { name, params := (List.range arity).map fun i => { id := i, ty := i64 }, retTy := i64, body }

def maxWord : Nat := 2 ^ 64 - 1

/-- At four call levels the inliner leaves a call under the outer rewrite.
Certificate endpoints expand it, exposing another literal to reassociation. -/
private def forward (name callee : String) : Decl :=
  cone name (.call 1 i64 callee [0] (.ret 1)) 1

private def cancelAfterCall (name callee : String) (c : Nat) : Decl :=
  cone name (.call 1 i64 callee [0] (lit 2 c (op 3 (.add .i64) [1, 2]
    (op 4 (.sub .i64) [3, 2] (.ret 4))))) 1

/-- One cone per rewrite; `t` cones apply the rewrite to a compound operand. -/
def corpus : List Decl := [
  -- The trailing +0 makes the base itself a changed, eligible cone.
  cone "astra_base" (lit 1 5 (op 2 (.add .i64) [0, 1] (lit 3 0 (op 4 (.add .i64) [2, 3] (.ret 4))))) 1,
  forward "astra_two" "astra_base",
  forward "astra_three" "astra_two",
  forward "astra_four" "astra_three",
  cancelAfterCall "astra" "astra_four" 7,
  cancelAfterCall "astra_wrap" "astra_four" maxWord,
  cancelAfterCall "astra_zero" "astra_four" (2 ^ 64 - 5),
  -- Reassociation after expansion also occurs inside a reduced remainder
  -- and a shift count. Both endpoint renderers mask shifts by 63.
  cone "astra_mask" (.call 1 i64 "astra_four" [0] (lit 2 7 (op 3 (.add .i64) [1, 2]
    (op 4 (.sub .i64) [3, 2] (lit 5 256 (op 6 (.urem .i64) [4, 5]
    (lit 7 63 (op 8 (.band .i64) [6, 7] (op 9 (.shl .i64) [0, 8] (.ret 9)))))))))) 1,
  cone "xor_overlap" (op 2 (.bxor .i64) [0, 1] (op 3 (.bxor .i64) [0, 2]
    (op 4 (.bxor .i64) [3, 2] (.ret 4)))),
  cone "add_zero"     (lit 2 0 (op 3 (.add .i64) [0, 2] (.ret 3))),
  cone "zero_add"     (lit 2 0 (op 3 (.add .i64) [2, 0] (.ret 3))),
  cone "add_assoc_c"  (lit 2 5 (op 3 (.add .i64) [0, 2] (lit 4 7 (op 5 (.add .i64) [3, 4] (.ret 5))))),
  cone "add_assoc_z"  (lit 2 3 (op 3 (.add .i64) [0, 2] (lit 4 (2 ^ 64 - 3) (op 5 (.add .i64) [3, 4] (.ret 5))))),
  cone "add_sub_c"    (lit 2 9 (op 3 (.add .i64) [0, 2] (op 4 (.sub .i64) [3, 2] (.ret 4)))),
  cone "add_sub_c_t"  (op 2 (.add .i64) [0, 1] (lit 3 9 (op 4 (.add .i64) [2, 3] (op 5 (.sub .i64) [4, 3] (.ret 5))))),
  cone "and_chain"    (lit 2 0xFF0 (op 3 (.band .i64) [0, 2] (lit 4 0x3C (op 5 (.band .i64) [3, 4] (.ret 5))))),
  cone "and_lowmask"  (lit 2 3 (op 3 (.band .i64) [0, 2] (lit 4 15 (op 5 (.band .i64) [3, 4] (.ret 5))))),
  cone "sub_zero"     (lit 2 0 (op 3 (.sub .i64) [0, 2] (.ret 3))),
  cone "sub_self"     (op 2 (.sub .i64) [0, 0] (op 3 (.add .i64) [2, 1] (.ret 3))),
  cone "sub_self_t"   (op 2 (.mul .i64) [0, 1] (op 3 (.sub .i64) [2, 2] (op 4 (.bor .i64) [3, 1] (.ret 4)))),
  cone "mul_one"      (lit 2 1 (op 3 (.mul .i64) [0, 2] (.ret 3))),
  cone "one_mul"      (lit 2 1 (op 3 (.mul .i64) [2, 0] (.ret 3))),
  cone "mul_zero"     (lit 2 0 (op 3 (.mul .i64) [0, 2] (op 4 (.add .i64) [3, 1] (.ret 4)))),
  cone "zero_mul"     (lit 2 0 (op 3 (.mul .i64) [2, 0] (op 4 (.add .i64) [3, 1] (.ret 4)))),
  cone "udiv_one"     (lit 2 1 (op 3 (.udiv .i64) [0, 2] (.ret 3))),
  cone "urem_one"     (lit 2 1 (op 3 (.urem .i64) [0, 2] (op 4 (.add .i64) [3, 1] (.ret 4)))),
  cone "mul_pow2"     (lit 2 8 (op 3 (.mul .i64) [0, 2] (.ret 3))),
  cone "pow2_mul"     (lit 2 16 (op 3 (.mul .i64) [2, 0] (.ret 3))),
  cone "mul_pow2_63"  (lit 2 (2 ^ 63) (op 3 (.mul .i64) [0, 2] (.ret 3))),
  cone "mul_pow2_t"   (op 2 (.add .i64) [0, 1] (lit 3 4 (op 4 (.mul .i64) [2, 3] (.ret 4)))),
  cone "udiv_pow2"    (lit 2 8 (op 3 (.udiv .i64) [0, 2] (.ret 3))),
  cone "udiv_pow2_t"  (op 2 (.bxor .i64) [0, 1] (lit 3 (2 ^ 40) (op 4 (.udiv .i64) [2, 3] (.ret 4)))),
  cone "urem_pow2"    (lit 2 8 (op 3 (.urem .i64) [0, 2] (.ret 3))),
  cone "urem_pow2_63" (lit 2 (2 ^ 63) (op 3 (.urem .i64) [0, 2] (.ret 3))),
  cone "urem_pow2_t"  (op 2 (.mul .i64) [0, 1] (lit 3 1024 (op 4 (.urem .i64) [2, 3] (.ret 4)))),
  cone "and_zero"     (lit 2 0 (op 3 (.band .i64) [0, 2] (op 4 (.add .i64) [3, 1] (.ret 4)))),
  cone "zero_and"     (lit 2 0 (op 3 (.band .i64) [2, 0] (op 4 (.add .i64) [3, 1] (.ret 4)))),
  cone "and_mask"     (lit 2 maxWord (op 3 (.band .i64) [0, 2] (.ret 3))),
  cone "mask_and"     (lit 2 maxWord (op 3 (.band .i64) [2, 0] (.ret 3))),
  cone "and_self"     (op 2 (.band .i64) [0, 0] (op 3 (.add .i64) [2, 1] (.ret 3))),
  cone "or_zero"      (lit 2 0 (op 3 (.bor .i64) [0, 2] (.ret 3))),
  cone "zero_or"      (lit 2 0 (op 3 (.bor .i64) [2, 0] (.ret 3))),
  cone "or_mask"      (lit 2 maxWord (op 3 (.bor .i64) [0, 2] (op 4 (.add .i64) [3, 1] (.ret 4)))),
  cone "mask_or"      (lit 2 maxWord (op 3 (.bor .i64) [2, 0] (op 4 (.add .i64) [3, 1] (.ret 4)))),
  cone "or_self"      (op 2 (.bor .i64) [0, 0] (op 3 (.add .i64) [2, 1] (.ret 3))),
  cone "xor_zero"     (lit 2 0 (op 3 (.bxor .i64) [0, 2] (.ret 3))),
  cone "zero_xor"     (lit 2 0 (op 3 (.bxor .i64) [2, 0] (.ret 3))),
  cone "xor_self"     (op 2 (.bxor .i64) [0, 0] (op 3 (.add .i64) [2, 1] (.ret 3))),
  cone "xor_cancel_r" (op 2 (.bxor .i64) [0, 1] (op 3 (.bxor .i64) [2, 1] (.ret 3))),
  cone "xor_cancel_l" (op 2 (.bxor .i64) [0, 1] (op 3 (.bxor .i64) [2, 0] (.ret 3))),
  cone "xor_cancel_t" (op 2 (.mul .i64) [0, 1] (op 3 (.bxor .i64) [2, 1] (op 4 (.bxor .i64) [3, 1] (.ret 4)))),
  cone "shl_zero"     (lit 2 0 (op 3 (.shl .i64) [0, 2] (.ret 3))),
  cone "shl_64"       (lit 2 64 (op 3 (.shl .i64) [0, 2] (.ret 3))),
  cone "lshr_zero"    (lit 2 0 (op 3 (.lshr .i64) [0, 2] (.ret 3))),
  cone "lshr_128"     (lit 2 128 (op 3 (.lshr .i64) [0, 2] (.ret 3))),
  cone "not_not"      (op 2 (.not .i64) [0] (op 3 (.not .i64) [2] (.ret 3))),
  cone "neg_neg"      (op 2 (.neg .i64) [0] (op 3 (.neg .i64) [2] (.ret 3))),
  cone "fold_add"     (lit 2 5 (lit 3 7 (op 4 (.add .i64) [2, 3] (op 5 (.add .i64) [4, 0] (.ret 5))))),
  cone "fold_sub"     (lit 2 5 (lit 3 7 (op 4 (.sub .i64) [2, 3] (op 5 (.add .i64) [4, 0] (.ret 5))))),
  cone "fold_mul"     (lit 2 5 (lit 3 7 (op 4 (.mul .i64) [2, 3] (op 5 (.add .i64) [4, 0] (.ret 5))))),
  cone "fold_udiv"    (lit 2 50 (lit 3 7 (op 4 (.udiv .i64) [2, 3] (op 5 (.add .i64) [4, 0] (.ret 5))))),
  cone "fold_udiv0"   (lit 2 50 (lit 3 0 (op 4 (.udiv .i64) [2, 3] (op 5 (.add .i64) [4, 0] (.ret 5))))),
  cone "fold_urem"    (lit 2 50 (lit 3 7 (op 4 (.urem .i64) [2, 3] (op 5 (.add .i64) [4, 0] (.ret 5))))),
  cone "fold_urem0"   (lit 2 50 (lit 3 0 (op 4 (.urem .i64) [2, 3] (op 5 (.add .i64) [4, 0] (.ret 5))))),
  cone "fold_bits"    (lit 2 0xF0 (lit 3 0x3C (op 4 (.band .i64) [2, 3] (op 5 (.bor .i64) [4, 2]
                        (op 6 (.bxor .i64) [5, 3] (op 7 (.add .i64) [6, 0] (.ret 7))))))),
  cone "fold_shift"   (lit 2 0xF0 (lit 3 68 (op 4 (.shl .i64) [2, 3] (op 5 (.lshr .i64) [4, 3]
                        (op 6 (.add .i64) [5, 0] (.ret 6)))))),
  cone "fold_notneg"  (lit 2 0xF0 (op 3 (.not .i64) [2] (op 4 (.neg .i64) [3] (op 5 (.add .i64) [4, 0] (.ret 5))))),
  cone "shift_mask"   (lit 2 63 (op 3 (.band .i64) [1, 2] (op 4 (.shl .i64) [0, 3] (.ret 4)))),
  cone "lshift_mask"  (lit 2 63 (op 3 (.band .i64) [1, 2] (op 4 (.lshr .i64) [0, 3] (.ret 4)))),
  cone "cse"          (op 2 (.mul .i64) [0, 1] (op 3 (.mul .i64) [0, 1] (op 4 (.bxor .i64) [2, 3]
                        (op 5 (.add .i64) [4, 1] (.ret 5))))),
  cone "hot_step"     (lit 2 8 (op 3 (.mul .i64) [0, 2] (lit 4 0 (op 5 (.add .i64) [3, 4]
                        (op 6 (.bxor .i64) [5, 1] (op 7 (.bxor .i64) [6, 1] (.ret 7))))))),
  cone "callee"       (lit 2 8 (op 3 (.mul .i64) [0, 2] (op 4 (.bxor .i64) [3, 1] (op 5 (.bxor .i64) [4, 1] (.ret 5))))),
  cone "caller"       (.call 2 i64 "callee" [0, 1] (lit 3 4 (op 4 (.mul .i64) [2, 3] (op 5 (.sub .i64) [0, 0]
                        (op 6 (.add .i64) [4, 5] (.ret 6)))))),
  cone "unary_mix"    (lit 1 32 (op 2 (.mul .i64) [0, 1] (lit 3 0 (op 4 (.bor .i64) [2, 3] (.ret 4))))) 1,
  cone "three_param"  (op 3 (.bxor .i64) [0, 1] (op 4 (.bxor .i64) [3, 1] (lit 5 2 (op 6 (.mul .i64) [2, 5]
                        (op 7 (.add .i64) [4, 6] (.ret 7)))))) 3,
  -- Keep x ^^^ (y ^^^ z) live on both sides of the proof. Only the trailing + 0 folds.
  cone "xor_right_nested" (op 3 (.bxor .i64) [1, 2] (op 4 (.bxor .i64) [0, 3]
                            (lit 5 0 (op 6 (.add .i64) [4, 5] (.ret 6))))) 3,
  cone "mixed_chain"  (lit 2 4 (op 3 (.mul .i64) [0, 2] (lit 4 16 (op 5 (.udiv .i64) [3, 4] (lit 6 8
                        (op 7 (.urem .i64) [5, 6] (lit 8 0 (op 9 (.bor .i64) [7, 8]
                        (op 10 (.add .i64) [9, 1] (.ret 10)))))))))),
  cone "nested_xor"   (op 2 (.add .i64) [0, 1] (op 3 (.bxor .i64) [2, 0] (op 4 (.bxor .i64) [3, 0]
                        (lit 5 0 (op 6 (.sub .i64) [4, 5] (.ret 6))))))
]

def corpusModule : LNIR0.Module := { moduleName := "KernelCertFixture", decls := corpus }

/-- The real `runOptimizeWith` proposal + pass + FastCheck path, without the benchmark. -/
def checkedTriples : List (Decl × Decl × FastCheckResult String) :=
  let optMod := optimizeModuleCore (proposeDagModule DagLand.produce [] corpusModule)
  corpus.filterMap fun dRef =>
    (optMod.findDecl? dRef.name).map fun dOpt =>
      (dRef, dOpt, fastCheckDeclPair dRef dOpt corpus optMod.decls)

def optDecls : List Decl :=
  (optimizeModuleCore (proposeDagModule DagLand.produce [] corpusModule)).decls

#guard corpus.length == 78
#guard checkedTriples.length == corpus.length
#guard checkedTriples.all fun (dRef, dOpt, fc) => coneCertEligible dRef dOpt fc

-- Preserve three distinct operands so simp must consider the permutation ordering guard.
#guard optDecls.any fun d =>
  d.name == "xor_right_nested" &&
    match d.body with
    | .letOp inner _ (.bxor .i64) [1, 2] (.letOp outer _ (.bxor .i64) [0, rhs] (.ret result)) =>
      rhs == inner && result == outer
    | _ => false

-- Guard against accidentally testing a fully inlined or uncancelled caller.
#guard optDecls.any fun d =>
  d.name == "astra" && d.body.callees == ["astra_base"] &&
    (renderBitVecCertBody? d.body optDecls).any (fun lines => lines.all (!containsSection · " - "))

def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

structure Elaborated where
  errors : List String
  env : Environment

/-- Start each elaboration from the frontend's immutable imports, excluding all
local declarations and any previously checked certificates. -/
def elabGenerated (src : String) : CoreM Elaborated := do
  let some env := (← getEnv).importEnv? | throwError "missing frontend imports"
  let inputCtx := Parser.mkInputContext src "<generated>"
  let s ← IO.processCommands inputCtx {} (Command.mkState env {} {})
  let errs ← (s.commandState.messages.toList.filter (·.severity == .error)).mapM (·.toString)
  return { errors := errs, env := s.commandState.env }

/-- Theorems of `env` whose last name component ends with `suffix` (private names included). -/
def theoremsEndingWith (env : Environment) (suffix : String) : List Name :=
  env.constants.map₂.foldl (init := []) fun acc n c =>
    match n, c with
    | .str _ s, .thmInfo _ => if s.endsWith suffix then n :: acc else acc
    | _, _ => acc

def axiomsOf (env : Environment) (n : Name) : IO (Array Name) := do
  let ctx : Core.Context := { fileName := "<generated>", fileMap := default }
  let (axs, _) ← (collectAxioms n : CoreM (Array Name)).toIO ctx { env }
  return axs

/-- Rewrite the result line of every endpoint `def` (a line satisfying `isEndpoint`) to
`(<result> + <one>)`: each endpoint body ends at the first blank line after its `def`. -/
def bumpEndpointResults (text : String) (isEndpoint : String → Bool) (one : String) : String := Id.run do
  let mut out : Array String := #[]
  let mut inside := false
  for line in text.splitOn "\n" do
    if inside && line.isEmpty then
      out := out.pop.push s!"  ({(out.back!.drop 2).toString} + {one})"
      inside := false
    if isEndpoint line then inside := true
    out := out.push line
  return String.intercalate "\n" out.toList

def forbiddenTokens : List String :=
  ["bv_decide", "native_decide", "ofReduceBool", "BVDecide", "decide", "axiom", "implemented_by", "extern"]

def check (label : String) (ok : Bool) : IO Unit :=
  unless ok do throw <| IO.userError s!"[OptimizeKernelCert] FAIL {label}"

/-- Clean elaboration: zero errors, one theorem per cone, each on standard axioms only. -/
def checkClean (label : String) (src : String) (suffix : String) : CoreM Unit := do
  let e ← elabGenerated src
  check s!"{label}: elaboration errors {e.errors.take 3}" e.errors.isEmpty
  -- Check that no proof or definition needs any of the test harness imports.
  -- Kernel replay needs constants only, so no extensions have to be initialized.
  let base ← importModules #[{ module := `Init }] {}
  let decls := e.env.constants.foldStage2 (fun cs n ci => cs.insert n ci) (∅ : Std.HashMap Name ConstantInfo)
  let thms := theoremsEndingWith e.env suffix
  check s!"{label}: {thms.length} theorems for {corpus.length} cones" (thms.length == corpus.length)
  for d in corpus do
    check s!"{label}: missing {d.name}{suffix} in replay" <|
      thms.any fun n => n.getString! == cleanNameOf d ++ suffix && decls.contains n
  let _ ← base.toKernelEnv.replay decls
  for n in thms do
    let axs ← axiomsOf e.env n
    check s!"{label}: {n} depends on {axs}" (axs.all standardAxioms.contains)

/-- Mutated elaboration: every cone's theorem fails, so it is not on standard axioms only. -/
def checkMutantKilled (label : String) (src : String) (suffix : String) : CoreM Unit := do
  let e ← elabGenerated src
  check s!"{label}: {e.errors.length} errors for {corpus.length} cones" (e.errors.length == corpus.length)
  let thms := theoremsEndingWith e.env suffix
  check s!"{label}: {thms.length} theorems for {corpus.length} cones" (thms.length == corpus.length)
  for n in thms do
    let axs ← axiomsOf e.env n
    let some r ← withEnv e.env (findDeclarationRangesCore? n) | throwError "missing range for {n}"
    check s!"{label}: expected unsolved goals for {n}" <|
      e.errors.any fun err => [r.range.pos.line:r.range.endPos.line + 1].toList.any fun line =>
        err.startsWith s!"<generated>:{line}:" &&
          ((err.splitOn "\n").headD "").endsWith ": error: unsolved goals"
    check s!"{label}: mutant {n} still proved" (!axs.all standardAxioms.contains)

/-- FastCheck accepts both pairs. Addition commutation is absent from the proof script,
and signed division cannot render even alongside a good cone. -/
private def checkRejection (root : System.FilePath) : IO Unit := do
  let add := cone "swap" (op 2 (.add .i64) [0, 1] (.ret 2))
  let swap := cone "swap" (op 2 (.add .i64) [1, 0] (.ret 2))
  let div := cone "signed" (lit 2 1 (op 3 (.sdiv .i64) [0, 2] (.ret 3)))
  for (a, b, good, reason) in [(add, swap, [], "unsolved goals"),
      (div, cone "signed" (.ret 0), checkedTriples.take 1, "cannot render eligible cone `signed`")] do
    let fc := fastCheckDeclPair a b
    check a.name (coneCertEligible a b fc)
    let paths := optimizeArtifactPaths root a.name
    IO.FS.createDirAll (root / "certs" / "Certs")
    for path in paths do IO.FS.writeFile path "-- stale"
    let err ← try
      let _ ← emitSplitArtifacts root a.name (a :: corpus) (b :: optDecls) (good ++ [(a, b, fc)])
      pure ""
    catch e => pure e.toString
    check s!"{a.name}: expected {reason}, got {err}" (err.contains reason)
    for path in paths do check s!"stale {path}" !(← path.pathExists)

def kernelCertE2E : CoreM Unit := do
  let root ← IO.FS.createTempDir
  try
    let (stage1, stage2, names) ← emitSplitArtifacts root "KernelCertFixture" corpus optDecls checkedTriples
    check s!"all cones certified ({names.length}/{corpus.length})" (names == corpus.map (·.name))
    let s1 ← IO.FS.readFile stage1
    let s2 ← IO.FS.readFile stage2
    for tok in forbiddenTokens do
      check s!"Stage-1 contains `{tok}`" (!containsSection s1 tok)
      check s!"Stage-2 contains `{tok}`" (!containsSection s2 tok)
    checkRejection (root / "reject")
    checkClean "Stage-1" s1 "_csimp"
    checkClean "Stage-2" s2 "_lnir_veir_cert"
    let isDef (pre suffix : String) (line : String) := line.startsWith pre && containsSection line suffix
    checkMutantKilled "Stage-1 opt" (bumpEndpointResults s1 (isDef "def " "_opt (") "1") "_csimp"
    checkMutantKilled "Stage-1 ref" (bumpEndpointResults s1 (isDef "def " "_ref (") "1") "_csimp"
    checkMutantKilled "Stage-2 opt" (bumpEndpointResults s2 (isDef "private def " "_lnir_opt (") "1#64")
      "_lnir_veir_cert"
    checkMutantKilled "Stage-2 ref" (bumpEndpointResults s2 (isDef "private def " "_lnir_ref (") "1#64")
      "_lnir_veir_cert"
  finally
    IO.FS.removeDirAll root

#eval kernelCertE2E

end LeanNative.Tests.OptimizeKernelCert
