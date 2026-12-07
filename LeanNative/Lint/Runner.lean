import LeanNative.Lint.Twins
import LeanNative.Lint.TrustedGate

/-!
# Repository Linter Runner (`LeanNative.Lint.Runner`)

Executes `no-sorry`, `no-forbidden-tcb`, `trusted-listed`, `trusted-size`, `twins`, and `layering`
across the repository root. Supports `--fix` (updating `TRUSTED.md` line counts) and `--json`.
-/

namespace LeanNative.Lint.Runner

open LeanNative.Lint.Twins
open LeanNative.Lint.TrustedGate

/-- Bounded directory tree collector (zero `partial`) returning sorted relative file paths. -/
def collectFiles (root : System.FilePath) (relDir : String) : Nat → IO (List String)
  | 0 => pure []
  | depth + 1 => do
    let dirPath := if relDir.isEmpty then root else root / relDir
    if !(← dirPath.pathExists) then return []
    let entries ← dirPath.readDir
    let sorted := entries.qsort (fun a b => a.fileName < b.fileName)
    let mut acc : List String := []
    for entry in sorted do
      let name := entry.fileName
      if name.startsWith "." || name == "verification" || name == "tacit-lanes" then
        continue
      let childRel := if relDir.isEmpty then name else relDir ++ "/" ++ name
      if ← entry.path.isDir then
        let sub ← collectFiles root childRel depth
        acc := acc ++ sub
      else if name.endsWith ".lean" || name.endsWith ".c" || name.endsWith ".h" then
        acc := acc ++ [childRel]
    return acc

def escapeJson (s : String) : String :=
  s.foldl (init := "") fun acc c =>
    if c == '"' then acc ++ "\\\""
    else if c == '\\' then acc ++ "\\\\"
    else if c == '\n' then acc ++ "\\n"
    else acc.push c

def findingToJson (f : LintFinding) : String :=
  s!"\{\"file\":\"{escapeJson f.file}\",\"line\":{f.line},\"rule\":\"{escapeJson f.rule}\",\"message\":\"{escapeJson f.message}\"}"

/-- Run all source-level TCB, `twins`, `TRUSTED.md`, and `layering` checks on `repoRoot`. -/
def lintRepository (repoRoot : System.FilePath) (fixCounts : Bool := false) : IO (List LintFinding) := do
  let files ← collectFiles repoRoot "" 8
  let mut findings : Array LintFinding := #[]
  let mut allDecls : Array (String × String × Nat) := #[]
  let mut requiredTrusted : List (String × Nat × String) := []
  let mut lineCounts : List (String × Nat) := []

  for rel in files do
    let content ← IO.FS.readFile (repoRoot / rel)
    let nLines := countLines content
    lineCounts := lineCounts ++ [(rel, nLines)]
    if rel.endsWith ".c" || rel.endsWith ".h" then
      requiredTrusted := requiredTrusted ++ [(rel, 1, "C/header source")]
    else if rel.endsWith ".lean" then
      let (code, comments) := splitCommentsAndStrings content
      let (codeFindings, markers) := scanLeanCode rel code
      for cf in codeFindings do
        findings := findings.push cf
      for lf in checkCoreLayering rel code do
        findings := findings.push lf
      if let (ln, tok) :: _ := markers then
        requiredTrusted := requiredTrusted ++ [(rel, ln, tok)]
      -- Check `twins` and `keptWords` across `LeanNative*` source files (excluding adversarial test fixtures)
      if (rel.startsWith "LeanNative" || rel == "lakefile.lean") && !rel.startsWith "LeanNative/Tests/" then
        for (dName, dLine) in declarations code do
          allDecls := allDecls.push (dName, rel, dLine)
        for cLine in findKeptCommentLines comments do
          findings := findings.push {
            file := rel, line := cLine, rule := "twins",
            message := "comment retains replaced/deprecated code (`legacy`, `deprecated`, or `kept for`)"
          }

  for (orig, twin, tFile, tLine) in findTwinPairs allDecls.toList do
    findings := findings.push {
      file := tFile, line := tLine, rule := "twins",
      message := s!"twin declaration `{twin}` alongside `{orig}` in same namespace"
    }

  let trustedPath := repoRoot / "TRUSTED.md"
  if !(← trustedPath.pathExists) then
    findings := findings.push {
      file := "TRUSTED.md", line := 1, rule := "trusted-listed",
      message := "missing root TRUSTED.md"
    }
  else
    let rawMd ← IO.FS.readFile trustedPath
    let md ←
      if fixCounts then
        let updated := updateTrustedMdCounts rawMd lineCounts
        if updated != rawMd then
          IO.FS.writeFile trustedPath updated
        pure updated
      else
        pure rawMd
    let entries := parseTrustedMd md
    for (reqFile, reqLine, reqReason) in requiredTrusted do
      unless entries.any (fun (p, _, _) => p == reqFile) do
        findings := findings.push {
          file := reqFile, line := reqLine, rule := "trusted-listed",
          message := s!"file contains trusted marker `{reqReason}` but is not listed in TRUSTED.md"
        }
    for (listedPath, listedLines, mdLine) in entries do
      match lineCounts.find? (·.1 == listedPath) with
      | none =>
        let fullP := repoRoot / listedPath
        if ← fullP.pathExists then
          let c ← IO.FS.readFile fullP
          let act := countLines c
          if act != listedLines then
            findings := findings.push {
              file := "TRUSTED.md", line := mdLine, rule := "trusted-size",
              message := s!"`{listedPath}` has {act} lines on disk, TRUSTED.md states {listedLines}"
            }
        else
          findings := findings.push {
            file := "TRUSTED.md", line := mdLine, rule := "trusted-size",
            message := s!"listed file `{listedPath}` does not exist"
          }
      | some (_, actual) =>
        if actual != listedLines then
          findings := findings.push {
            file := "TRUSTED.md", line := mdLine, rule := "trusted-size",
            message := s!"`{listedPath}` has {actual} lines on disk, TRUSTED.md states {listedLines}"
          }
  return findings.toList

def runCLI (args : List String) : IO UInt32 := do
  let fix := args.contains "--fix"
  let json := args.contains "--json"
  let findings ← lintRepository (System.FilePath.mk ".") fix
  if json then
    let items := String.intercalate "," (findings.map findingToJson)
    IO.println s!"\{\"ok\":{findings.isEmpty},\"finding_count\":{findings.length},\"findings\":[{items}]}"
  else if findings.isEmpty then
    IO.println "[lean-native lint] PASS (0 findings: no-sorry, no-forbidden-tcb, trusted-listed, trusted-size, twins, layering)"
  else
    IO.eprintln s!"[lean-native lint] FAIL ({findings.length} findings):"
    for f in findings do
      IO.eprintln s!"  {f.file}:{f.line}: [{f.rule}] {f.message}"
  return if findings.isEmpty then 0 else 1

end LeanNative.Lint.Runner
