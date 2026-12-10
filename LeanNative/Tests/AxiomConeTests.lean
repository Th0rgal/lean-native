import LeanNative.Proofs.AxiomAudit
import LeanNative.Driver.Optimize

/-!
# Cone-audit and certificate-binding regressions (`LeanNative.Tests.AxiomConeTests`)

Compile-time probes for the reachable-constant cone screen and the Stage-2 certificate
statement-origin binding:

1. Boundary pins: a toolchain constant sits inside the boundary; a registered theorem of this
   repository and a locally elaborated constant sit outside it.
2. Clean roots: the cone audit reports nothing for representative registered theorems.
3. Screen non-vacuity: the flag screens fire on real toolchain constants (scanned from the live
   environment, so the probes can never pass vacuously), the axiom-grade screen refuses the
   collector-era escape hatches and admits the registered pure axioms, and the hidden-body
   constant the first audit run surfaced is walked rather than rejected.
   End to end, a theorem reaching a local `axiom` through an instance and an auxiliary def is
   rejected, the constructor-list edge reaches it from an inductive, and a smoke test reaches it
   from that inductive's recursor.
4. Certificate binding: the canonical endpoint render is deterministic, carries the ingested
   declarations' fingerprints on its first line, and the containment check used by the
   fail-closed gates accepts the exact section and refuses a tampered one. The precheck probes
   below cover swapped fingerprints, missing fingerprint lines, and non-canonical declarations
   (indentation, extra spaces, another keyword, a guillemet name, `{` or `[` directly after the
   name, and a declaration whose body continues on the next line). A declaration whose keyword and
   identifier are split across separate lines is still treated as absent.
-/

namespace LeanNative.Tests.AxiomCone

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Proofs
open LeanNative.Driver.Optimize

/-- Locally elaborated probe constant: its module index is `none`, so it sits outside the
toolchain boundary. -/
def coneProbeLocal : Nat := 1

run_cmd do
  let env ← Lean.getEnv
  unless isSysrootConst env ``Nat.add do
    throwError "boundary pin: `Nat.add` should sit inside the toolchain boundary"
  unless !isSysrootConst env ``LeanNative.Proofs.Passes.peephole_mul8_eq_shl3 do
    throwError "boundary pin: a registered theorem of this repository should sit outside the boundary"
  unless !isSysrootConst env ``LeanNative.Tests.AxiomCone.coneProbeLocal do
    throwError "boundary pin: a locally elaborated constant should sit outside the boundary"

run_cmd do
  let env ← Lean.getEnv
  let roots := pureKernelTheorems.take 3 ++ bvDecideTheorems.take 2
  let vs := auditCone env roots
  unless vs.isEmpty do
    throwError "clean roots: expected no cone violations, found {renderConeViolations vs}"

run_cmd do
  let env ← Lean.getEnv
  let consts := env.constants.toList
  for reason in ["u-flagged declaration", "p-flagged declaration"] do
    let hit := consts.find? fun p =>
      isSysrootConst env p.1 && screenFlagged p.2 == some reason
    unless hit.isSome do
      throwError "screen non-vacuity: no toolchain constant exercises reason `{reason}`"
  let probeAxiomGrade (n : Lean.Name) : Option String :=
    match env.find? n with
    | some ci => screenAxiomGrade ci
    | none => some "probe constant absent"
  let unregistered := consts.filter fun p =>
    screenAxiomGrade p.2 == some "unregistered axiom-grade declaration"
  unless unregistered.length >= 3 do
    throwError "axiom-grade screen: expected unregistered axiom-grade constants in the live environment"
  unless probeAxiomGrade ``propext == none do
    throwError "axiom-grade screen: a registered pure axiom must be admitted"
  -- The derived instance the first audit run surfaced: outside the boundary, unflagged, and its
  -- kernel-checked witness is walked (an audit rooted at it reports nothing).
  unless !isSysrootConst env ``LeanNative.IR.LNIR0.instReprCode.repr do
    throwError "hidden-body probe: the derived instance should sit outside the boundary"
  match env.find? ``LeanNative.IR.LNIR0.instReprCode.repr with
  | some ci =>
    unless screenFlagged ci == none do
      throwError "hidden-body probe: the derived instance should carry no flag"
    let vs := auditCone env [``LeanNative.IR.LNIR0.instReprCode.repr]
    unless vs.isEmpty do
      throwError "hidden-body probe: walking the derived instance should report nothing, found {renderConeViolations vs}"
  | none => throwError "hidden-body probe: derived instance absent, the probe would be vacuous"

/-- Local, unregistered axiom for the end-to-end rejection probe. It only lives in this test module. -/
axiom coneProbeAxiom : ∀ n : Nat, n + 0 = n

class ConeProbeClass (α : Type) where
  law : ∀ n : Nat, n + 0 = n

/-- The instance hides the axiom one step away from the theorem. -/
instance coneProbeInst : ConeProbeClass Nat := ⟨coneProbeAxiom⟩

/-- Auxiliary definition between the theorem and the instance. -/
def coneProbeAux : ConeProbeClass Nat := inferInstance

theorem coneProbeUsesAxiom (n : Nat) : n + 0 = n :=
  @ConeProbeClass.law Nat coneProbeAux n

/-- The axiom is reachable from this inductive only through its constructor list. -/
inductive ConeProbeInd : Type where
  | mk (h : (0 : Nat) + 0 = 0) (e : h = coneProbeAxiom 0)

run_cmd do
  let env ← Lean.getEnv
  let vs := auditCone env [``coneProbeUsesAxiom]
  unless vs.contains (``coneProbeAxiom, "unregistered axiom-grade declaration") do
    throwError "end-to-end: the cone audit should reject a theorem reaching a local axiom through an instance and an auxiliary def, found {renderConeViolations vs}"
  let axs ← Lean.Elab.Command.liftCoreM <| Lean.collectAxioms ``coneProbeUsesAxiom
  unless axs.contains ``coneProbeAxiom do
    throwError "end-to-end: the collector should also report the local axiom (the cone walk is redundant with it)"
  let vsInd := auditCone env [``ConeProbeInd]
  unless vsInd.contains (``coneProbeAxiom, "unregistered axiom-grade declaration") do
    throwError "ctor edge: the cone audit should reach the axiom through the inductive's constructor list, found {renderConeViolations vsInd}"
  -- Regression smoke test only: it does not isolate the `recInfo.all` edge. A recursor's type
  -- always names every inductive of its block (the major premise and one motive per sibling), so
  -- the type edge already reaches what `all` lists, and no fixture can make `all` necessary.
  let vsRec := auditCone env [``ConeProbeInd.rec]
  unless vsRec.contains (``coneProbeAxiom, "unregistered axiom-grade declaration") do
    throwError "rec smoke: the cone audit should reach the axiom from the recursor, found {renderConeViolations vsRec}"

/-- Minimal renderable declaration pair for the certificate-binding probes. -/
def coneProbeDecl : Decl :=
  { name := "probe_cone_identity"
    params := [{ id := 0, ty := .scalar .i64 }]
    retTy := .scalar .i64
    body := .ret 0 }

#guard hexOfUInt64 255 == "ff"
#guard containsSection "abcdef" "cde" == true
#guard containsSection "abcdef" "xyz" == false
#guard cleanNameOf coneProbeDecl == "probe_cone_identity"
/-- Same name, parameters and body as `coneProbeDecl`, but `recursive := true`: a drifted
declaration. -/
def coneProbeDeclDrift : Decl :=
  { coneProbeDecl with recursive := true }

#guard coneProbeDecl.structuralHash != coneProbeDeclDrift.structuralHash
#guard match renderCertEndpoints coneProbeDecl coneProbeDecl [] [],
             renderCertEndpoints coneProbeDecl coneProbeDeclDrift [] [] with
       | some (fp :: _), some (fpDrift :: _) => fp != fpDrift
       | _, _ => false
#guard (renderCertEndpoints coneProbeDecl coneProbeDecl [] []).isSome
#guard match renderCertEndpoints coneProbeDecl coneProbeDecl [] [] with
       | some (fp :: _) =>
         containsSection fp (hexOfUInt64 coneProbeDecl.structuralHash)
       | _ => false
#guard match renderCertEndpoints coneProbeDecl coneProbeDecl [] [] with
       | some sectionLines =>
         let sect := String.intercalate "\n" sectionLines
         containsSection ("prefix\n" ++ sect ++ "\nsuffix") sect &&
         !containsSection ("prefix\n" ++ sect.drop 1 ++ "\nsuffix") sect
       | none => false

/-- Two cones whose names are suffix-related (`a` / `ba`), for the per-name precheck probes. -/
def coneProbeA : Decl := { coneProbeDecl with name := "a" }
def coneProbeBA : Decl := { coneProbeDecl with name := "ba", recursive := true }

def coneProbeSect (d : Decl) : String :=
  String.intercalate "\n" ((renderCertEndpoints d d [] []).getD [])

def coneProbeSections : List (String × String) :=
  [("a", coneProbeSect coneProbeA), ("ba", coneProbeSect coneProbeBA)]

def coneProbeFp (d : Decl) : String := ((coneProbeSect d).splitOn "\n").headD ""

/-- Swap the first line of each rendered section: each cone now carries the other's fingerprint. -/
def coneProbeSwapped : String :=
  let a := (coneProbeSect coneProbeA).splitOn "\n"
  let ba := (coneProbeSect coneProbeBA).splitOn "\n"
  String.intercalate "\n" ((coneProbeFp coneProbeBA :: a.drop 1) ++ (coneProbeFp coneProbeA :: ba.drop 1))

#guard coneProbeFp coneProbeA != coneProbeFp coneProbeBA
#guard certFingerprintsByName (coneProbeSect coneProbeA) == [("a", some (coneProbeFp coneProbeA))]
-- An untouched file passes.
#guard certPrecheckMismatches (coneProbeSect coneProbeA ++ "\n" ++ coneProbeSect coneProbeBA)
         coneProbeSections == []
-- Swapped fingerprint lines: both fingerprints still occur in the file, but each is attached to
-- the wrong cone, so the per-name precheck refuses both.
#guard certPrecheckMismatches coneProbeSwapped coneProbeSections == ["a", "ba"]
-- A file holding only `ba`, with `ba`'s canonical fingerprint: `a` is not matched through
-- `ba_lnir_ref`, so it is reported absent rather than mismatched.
#guard certPrecheckMismatches (coneProbeSect coneProbeBA)
         [("a", coneProbeSect coneProbeA)] == []
-- The same file checked against a drifted `ba` (`recursive := false`): its fingerprint differs.
#guard certPrecheckMismatches (coneProbeSect coneProbeBA)
         [("ba", coneProbeSect { coneProbeBA with recursive := false })] == ["ba"]

def coneProbeALines : List String := (coneProbeSect coneProbeA).splitOn "\n"

-- Fail-closed: no fingerprint line above the def.
#guard certPrecheckMismatches (String.intercalate "\n" (coneProbeALines.drop 1))
         [("a", coneProbeSect coneProbeA)] == ["a"]
-- Fail-closed: a line between the fingerprint and the def.
#guard certPrecheckMismatches
         (String.intercalate "\n" (coneProbeALines.take 1 ++ ["-- interposed"] ++ coneProbeALines.drop 1))
         [("a", coneProbeSect coneProbeA)] == ["a"]
-- Fail-closed: a duplicate def where one copy carries a bad fingerprint.
#guard certPrecheckMismatches
         (coneProbeSect coneProbeA ++ "\n" ++
          String.intercalate "\n" (coneProbeFp coneProbeBA :: coneProbeALines.drop 1))
         [("a", coneProbeSect coneProbeA)] == ["a"]

/-- `a`'s section with its def line replaced by `defLine`, fingerprint kept directly above. -/
def coneProbeAWithDef (defLine : String) : String :=
  String.intercalate "\n" (coneProbeALines.take 1 ++ [defLine] ++ coneProbeALines.drop 2)

#guard coneProbeALines[1]? == some "private def a_lnir_ref (v_0 : BitVec 64) : BitVec 64 :="
-- Fail-closed: non-canonical declarations of `a_lnir_ref` count as a mismatch, not as absent.
#guard certPrecheckMismatches (coneProbeAWithDef "  private def a_lnir_ref (v_0 : BitVec 64) : BitVec 64 :=")
         [("a", coneProbeSect coneProbeA)] == ["a"]
#guard certPrecheckMismatches (coneProbeAWithDef "private  def a_lnir_ref (v_0 : BitVec 64) : BitVec 64 :=")
         [("a", coneProbeSect coneProbeA)] == ["a"]
#guard certPrecheckMismatches (coneProbeAWithDef "def a_lnir_ref (v_0 : BitVec 64) : BitVec 64 :=")
         [("a", coneProbeSect coneProbeA)] == ["a"]
#guard certPrecheckMismatches (coneProbeAWithDef "private abbrev a_lnir_ref (v_0 : BitVec 64) : BitVec 64 :=")
         [("a", coneProbeSect coneProbeA)] == ["a"]
-- Fail-closed edge forms: a guillemet name, `{` or `[` directly after the name, a declaration
-- split across lines, and the `instance` / `structure` keywords are mismatches, not absences.
#guard certPrecheckMismatches (coneProbeAWithDef "private def «a_lnir_ref» (v_0 : BitVec 64) : BitVec 64 :=")
         [("a", coneProbeSect coneProbeA)] == ["a"]
#guard certPrecheckMismatches (coneProbeAWithDef "private def a_lnir_ref{v_0 : BitVec 64} : BitVec 64 :=")
         [("a", coneProbeSect coneProbeA)] == ["a"]
#guard certPrecheckMismatches (coneProbeAWithDef "private def a_lnir_ref[v_0 : BitVec 64] : BitVec 64 :=")
         [("a", coneProbeSect coneProbeA)] == ["a"]
#guard certPrecheckMismatches (coneProbeAWithDef "private def a_lnir_ref\n (v_0 : BitVec 64) : BitVec 64 :=")
         [("a", coneProbeSect coneProbeA)] == ["a"]
#guard certPrecheckMismatches (coneProbeAWithDef "instance a_lnir_ref (v_0 : BitVec 64) : BitVec 64 :=")
         [("a", coneProbeSect coneProbeA)] == ["a"]
#guard certPrecheckMismatches (coneProbeAWithDef "structure a_lnir_ref (v_0 : BitVec 64) : BitVec 64 :=")
         [("a", coneProbeSect coneProbeA)] == ["a"]

end LeanNative.Tests.AxiomCone
