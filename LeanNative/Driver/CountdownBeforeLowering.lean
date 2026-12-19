import LeanNative.Driver.CountdownStepSyntax
import Lean.Compiler.LCNF.PhaseExt

/-! Optional per-call observer for definition-only files using Init.
Elaborate a private copy of the parsed commands with code generation suppressed.
No changes to the input file, compiler hooks, or normal ingest. This captures
elaborated declarations before lowering in the separate observer only. -/
namespace LeanNative.Countdown.BeforeLowering
open Lean Lean.Elab Lean.Elab.Frontend

abbrev Table := Array Source.Snapshot

/-- Modify only the empty noncomputable slot of the pinned declaration grammar.
Attributes, names, source positions, types and bodies stay in their original syntax. -/
private def shadow (cmd : Syntax) : Option Syntax := do
  if cmd.isOfKind ``Parser.Command.moduleDoc then return cmd
  guard (cmd.isOfKind ``Parser.Command.declaration && cmd[1].isOfKind ``Parser.Command.definition)
  let mods := cmd[0]
  guard (mods.getNumArgs == 7 && mods[4].getNumArgs == 0)
  let marker := mkNode ``Parser.Command.«noncomputable» #[mkAtom "noncomputable"]
  return cmd.setArg 0 (mods.setArg 4 (mkNullNode #[marker]))

private def collect : Nat → FrontendM (Option Environment)
  | 0 => pure none
  | fuel + 1 => do
    updateCmdPos
    let s ← getCommandState
    if s.messages.hasErrors then return none
    let scope := s.scopes.head!
    let (cmd, ps, msgs) := Parser.parseCommand (← getInputContext)
      { env := s.env, options := scope.opts, currNamespace := scope.currNamespace,
        openDecls := scope.openDecls } (← getParserState) s.messages
    if msgs.hasErrors then return none
    if cmd.isOfKind ``Parser.Command.eoi then return some s.env
    let some stx := shadow cmd | return none
    setParserState ps
    setMessages msgs
    elabCommandAtFrontend stx
    collect fuel

/-- Run in a fresh, already initialized header environment supplied by the
caller. This function never imports modules or enables initializers. Fuel covers
at most 255 commands plus end of input. -/
private def earlyEnv (src file : String) (env : Environment) : IO (Option Environment) := do
  let opts := Elab.async.set {} false
  let ctx := Parser.mkInputContext src file
  let (header, ps, msgs) ← Parser.parseHeader ctx
  if msgs.hasErrors || (headerToImports header).any (·.module != `Init) then return none
  let init : Frontend.State := {
    commandState := Command.mkState env msgs opts, parserState := ps, cmdPos := ps.pos }
  let (out, _) ← ((collect 256).run {inputCtx := ctx}).run init
  return out

/-- Reject even a successful elaboration if any local compiler phase has output.
This API is for trusted inputs, like the ordinary Lean frontend. -/
def observe (src file : String) (initial : Environment) (roots : Array Name) :
    IO (Option (Table × Environment)) := do
  try
    if roots.isEmpty || roots.size > Source.maxDeps || roots.toList.eraseDups.length != roots.size then
      return none
    let some env ← earlyEnv src file initial | return none
    unless (Compiler.LCNF.baseExt.getState env).isEmpty &&
        (Compiler.LCNF.monoExt.getState env).isEmpty &&
        (Compiler.LCNF.impureExt.getState env).isEmpty do return none
    let mut result := #[]
    for root in roots do
      let snapshot := Source.observe env root
      if snapshot.deps.any (fun d => d.kind == .local && initial.contains d.name) then return none
      if (StepSyntax.recognize env snapshot).isNone then return none
      result := result.push snapshot
    return some (result, env)
  catch _ => return none

/-- Keep only the per-call side table. -/
def capture (src file : String) (initial : Environment) (roots : Array Name) : IO (Option Table) := do
  return (← observe src file initial roots).map Prod.fst

/-- Key by module, declaration and parameter position. Always recheck the full
observation in the actual environment, including local compiler attributes. -/
def lookup (env : Environment) (table : Table) (root : Name) (position : Nat) :
    Option Source.Snapshot := do
  guard (table.size ≤ Source.maxDeps)
  let #[s] := table.filter fun s =>
    s.module == env.mainModule && s.decl == root && s.binderIndex == position | none
  guard (StepSyntax.recognize env s).isSome
  return s

end LeanNative.Countdown.BeforeLowering
