import LeanNative.Driver.CountdownSource

/-!
Recheck an elaborated source snapshot before using it to propose a countdown proof.
Imported declarations still require an independently pinned environment. Reject local
compiler replacements until a separate proof connects them to the compiled body.
-/
namespace LeanNative.Countdown.Attributes

open Lean LeanNative.Countdown.Source

inductive Reason where
  | stale
  | unsupported (status : Status)
  | implementedBy (decl : Name)
  | externalCode (decl : Name)
  | csimp (decl : Name)
  deriving BEq, Repr

/-- Only a successful current observation can produce a list of local definitions.
The caller still has to validate the supported step language and compiled declaration. -/
def check (env : Environment) (stored : Snapshot) : Except Reason (Array Name) := do
  if stored.status.isReject then throw (.unsupported stored.status)
  let fresh := observe env stored.decl
  if fresh.status.isReject then throw (.unsupported fresh.status)
  unless sameSnapshot fresh stored do throw .stale
  let rewrites := (Compiler.CSimp.ext.getState env).map
  let mut names := #[]
  for d in fresh.deps do
    -- A local theorem can replace an imported operation.
    if (rewrites.find? d.name).isSome then throw (.csimp d.name)
    if d.kind == .local then
      if (Compiler.getImplementedBy? env d.name).isSome then throw (.implementedBy d.name)
      if (getExternAttrData? env d.name).isSome then throw (.externalCode d.name)
      if d.name != fresh.decl then names := names.push d.name
  return names

end LeanNative.Countdown.Attributes
