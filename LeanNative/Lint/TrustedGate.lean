import LeanNative.Lint.Twins

/-!
# Line-Locked `TRUSTED.md`, Forbidden-TCB & Layering Gates (`LeanNative.Lint.TrustedGate`)

Enforces five mechanical repository invariants (modelled after `tacitresearch/lanes`):
1. `no-sorry`: zero `sorry`, `admit`, or `sorryAx` tokens in code.
2. `no-forbidden-tcb`: zero `native_decide`, `+native`, `ofReduceBool`, `ofReduceNat`,
   `trustCompiler`, or `debug.skipKernelTC` tokens anywhere in code.
3. `trusted-listed`: every `.c` / `.h` file and every `.lean` file containing `partial`, `unsafe`,
   `axiom`, `opaque`, `panic!`, `panic`, `unreachable!`, `extern`, `implemented_by`, or `bv_decide`
   MUST appear in `TRUSTED.md` formatted as `` `path/to/File`, N lines ``.
4. `trusted-size`: every `` `path/to/File`, N lines `` entry in `TRUSTED.md` MUST exist on disk
   and match the file's exact line count `N` (`--fix` updates `N` deterministically).
5. `layering`: Core `LeanNative` modules never import `LeanNative.Proofs.*`,
   `LeanNative.Semantics.*`, `LeanNative.Tests.*`, `LeanNativeProofs`, `LeanNativeTests`,
   or opt-in targets `LeanNative.{Metal,CUDA,TPU,Embedded}.*`.
-/

namespace LeanNative.Lint.TrustedGate

open LeanNative.Lint.Twins

structure LintFinding where
  file    : String
  line    : Nat
  rule    : String
  message : String
  deriving Repr, DecidableEq, Inhabited

/-- Includes `.` so `.extern` / `DeclValue.extern` is not confused with bare `@[extern]` / `@[inline, extern]`. -/
def isWordChar (c : Char) : Bool :=
  c.isAlphanum || c == '_' || c == '.' || c == '!' || c == '?' || c == '\''

def isStrictWordChar (c : Char) : Bool :=
  c.isAlphanum || c == '_' || c == '!' || c == '?' || c == '\''

def containsTokenBy (wordChar : Char → Bool) (line tok : String) : Bool :=
  if tok.isEmpty then false
  else
    let parts := line.splitOn tok
    parts.length > 1 && Id.run do
      let mut hit := false
      for idx in [0:parts.length - 1] do
        let prev := parts[idx]!.toList.getLast?
        let next := parts[idx + 1]!.toList.head?
        let prevOk := prev.all (!wordChar ·)
        let nextOk := next.all fun c =>
          !(c.isAlphanum || c == '_' || c == '\'' || (!tok.endsWith "!" && (c == '!' || c == '?')))
        if prevOk && nextOk then hit := true
      return hit

def hasWord (line tok : String) : Bool :=
  containsTokenBy isWordChar line tok

def hasStrictWord (line tok : String) : Bool :=
  containsTokenBy isStrictWordChar line tok

def hasSubstr (line sub : String) : Bool :=
  !sub.isEmpty && (line.splitOn sub).length > 1

def forbiddenTcbTokens : List String :=
  ["native_decide", "ofReduceBool", "ofReduceNat", "trustCompiler"]

def forbiddenTcbSubstrs : List String :=
  ["+native", "debug.skipKernelTC"]

def wordTrustedTokens : List String :=
  ["partial", "unsafe", "axiom", "opaque", "extern", "implemented_by"]

def strictTrustedTokens : List String :=
  ["panic!", "panic", "unreachable!", "bv_decide"]

def countLines (content : String) : Nat :=
  if content.isEmpty then 0
  else
    let parts := content.splitOn "\n"
    if content.endsWith "\n" then parts.length - 1 else parts.length

/-- Scan one Lean file's comment/string-stripped `code` for `no-sorry`, `no-forbidden-tcb`, and `trusted` markers. -/
def scanLeanCode (relPath : String) (code : String) : List LintFinding × List (Nat × String) := Id.run do
  let mut findings : Array LintFinding := #[]
  let mut markers : Array (Nat × String) := #[]
  for (line, idx) in (code.splitOn "\n").zipIdx do
    let ln := idx + 1
    if hasStrictWord line "sorry" || hasWord line "admit" || hasSubstr line "sorryAx" then
      findings := findings.push {
        file := relPath, line := ln, rule := "no-sorry",
        message := "forbidden `sorry` / `admit` / `sorryAx` token in code"
      }
    for f in forbiddenTcbTokens do
      if hasStrictWord line f || hasSubstr line ("Lean." ++ f) then
        findings := findings.push {
          file := relPath, line := ln, rule := "no-forbidden-tcb",
          message := s!"forbidden TCB bypass `{f}`"
        }
    for fs in forbiddenTcbSubstrs do
      if hasSubstr line fs then
        findings := findings.push {
          file := relPath, line := ln, rule := "no-forbidden-tcb",
          message := s!"forbidden TCB bypass `{fs}`"
        }
    for t in wordTrustedTokens do
      if hasWord line t || hasSubstr line ("Lean." ++ t) || hasSubstr line ("_root_.Lean." ++ t) then
        markers := markers.push (ln, t)
    for st in strictTrustedTokens do
      if hasStrictWord line st then
        markers := markers.push (ln, st)
  return (findings.toList, markers.toList)

/-- Parse `` `path/to/File`, N lines `` entries from `TRUSTED.md`. -/
def parseTrustedLineEntry? (line : String) : Option (String × Nat) := do
  let t := line.trimAscii.toString
  if !t.startsWith "`" then none
  else
    let rest := (t.drop 1).toString
    match rest.splitOn "`, " with
    | path :: tail :: _ =>
      let numPart := (tail.splitOn " lines").headD ""
      let n ← numPart.trimAscii.toString.toNat?
      some (path, n)
    | _ => none

def parseTrustedMd (md : String) : List (String × Nat × Nat) :=
  (md.splitOn "\n").zipIdx.filterMap fun (line, idx) =>
    match parseTrustedLineEntry? line with
    | some (path, count) => some (path, count, idx + 1)
    | none => none

/-- Rewrite line counts in `TRUSTED.md` using actual file line counts (`lean-native lint --fix`). -/
def updateTrustedMdCounts (md : String) (actualCounts : List (String × Nat)) : String :=
  let lines := (md.splitOn "\n").map fun line =>
    match parseTrustedLineEntry? line with
    | none => line
    | some (path, _) =>
      match actualCounts.find? (·.1 == path) with
      | none => line
      | some (_, actual) =>
        let trailingSlash := if line.trimAscii.toString.endsWith "\\" then "\\" else ""
        s!"`{path}`, {actual} lines{trailingSlash}"
  String.intercalate "\n" lines

def isCoreModulePath (relPath : String) : Bool :=
  relPath == "LeanNative.lean" ||
  relPath == "LeanNative/Spec.lean" ||
  relPath.startsWith "LeanNative/IR/" ||
  relPath.startsWith "LeanNative/Transform/" ||
  relPath.startsWith "LeanNative/Backend/" ||
  relPath.startsWith "LeanNative/Lint/" ||
  relPath.startsWith "LeanNative/Driver/"

def forbiddenCoreImports : List String :=
  [ "LeanNative.Proofs"
  , "LeanNative.Semantics"
  , "LeanNative.Tests"
  , "LeanNativeProofs"
  , "LeanNative.AMDGPU"
  , "LeanNativeAMDGPU"
  , "LeanNativeTests"
  , "LeanNative.Metal"
  , "LeanNative.CUDA"
  , "LeanNative.TPU"
  , "LeanNative.Embedded"
  , "LeanNative.SPIRV"
  , "LeanNative.GPU"
  , "LeanNativeSPIRV"
  , "LeanNativeGPU"
  , "LeanNativeMetal"
  , "LeanNativeCUDA"
  , "LeanNativeTPU"
  , "LeanNativeEmbedded" ]

/-- Strip Lean 4.36 module-system import modifiers (`public`, `private`, `meta`, `all`) to extract `import <modName>`. -/
private def extractImportedModule? (words : List String) : Option String :=
  let rec dropPre : List String → List String
    | "public" :: rest | "private" :: rest | "meta" :: rest => dropPre rest
    | other => other
  match dropPre words with
  | "import" :: "all" :: modName :: _ => some modName
  | "import" :: modName :: _ => some modName
  | _ => none

/-- Enforce `layering` on Core `LeanNative` modules: executable compiler code never links proofs, tests, or opt-in GPU/embedded targets. -/
def checkCoreLayering (relPath : String) (code : String) : List LintFinding := Id.run do
  if !isCoreModulePath relPath then return []
  let mut findings : Array LintFinding := #[]
  for (line, idx) in (code.splitOn "\n").zipIdx do
    let words := (line.split Char.isWhitespace).toList.map (·.toString) |>.filter (· != "")
    if let some modName := extractImportedModule? words then
      if forbiddenCoreImports.any (fun p => modName == p || modName.startsWith (p ++ ".")) then
        findings := findings.push {
          file := relPath, line := idx + 1, rule := "layering",
          message := s!"Core module `{relPath}` cannot import `{modName}`"
        }
  return findings.toList

end LeanNative.Lint.TrustedGate
