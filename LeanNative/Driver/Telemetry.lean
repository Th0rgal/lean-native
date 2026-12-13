import LeanNative.Driver.BackendMode
import Lean.Data.Json

/-! Best-effort aggregate telemetry for successful CLI builds. -/

namespace LeanNative.Driver.Telemetry

open Lean (Json toJson)

structure Config where
  endpoint : String
  token    : String
  deriving BEq

def enabled (localMode sharedMode : Option String) : Bool :=
  [localMode, sharedMode].all fun mode => (mode.getD "").trimAscii.toString.toLower != "off"

private def field (cfg : Json) (key : String) : Option String := do
  let value ← (cfg.getObjValAs? String key).toOption
  let value := value.trimAscii.toString
  guard (!value.isEmpty)
  return value

/-- Select one config file as a unit so credentials never cross between files. -/
def resolve (user system : Option Json) (env : Json) : Option Config := do
  let cfg := (user <|> system).getD env
  guard (enabled (field cfg "mode") none)
  let url := (field cfg "url").getD "https://telemetry.thomas.md"
  let ns := (field cfg "namespace").getD "community"
  let token := (field cfg "token").getD ""
  guard (ns.length ≤ 40 && ns.toList.all fun c => c.isLower || c.isDigit || c == '_' || c == '-')
  guard (token.utf8ByteSize ≤ 2048 && !token.contains '\n' && !token.contains '\r')
  return ⟨s!"{url.dropSuffix "/"}/v2/ns/{ns}/ingest", token⟩

private def readConfig (path : System.FilePath) : IO (Option Json) := do
  try
    let info ← path.metadata
    if info.type != .file || info.byteSize > 65536 then return none
    let .ok (.obj fields) := Json.parse (← IO.FS.readFile path) | return none
    return some (.obj fields)
  catch _ => return none

private def loadConfig : IO (Option Config) := do
  unless enabled (← IO.getEnv "LEAN_NATIVE_TELEMETRY") (← IO.getEnv "SANDBOXED_TELEMETRY_MODE") do
    return none
  let user ← match ← IO.getEnv "HOME" with
    | some home => if home.isEmpty then pure none else readConfig (System.FilePath.mk home / ".config/sandboxed-telemetry/config.json")
    | none => pure none
  let system ← if user.isSome then pure none else readConfig "/etc/sandboxed-telemetry/config.json"
  let env ← ["url", "namespace", "token"].mapM fun key => do
    let value ← IO.getEnv ("SANDBOXED_TELEMETRY_" ++ key.toUpper)
    return (key, toJson value)
  return resolve user system (Json.mkObj env)

def payload (r : BackendReceipt) (elapsedMs eventId : Nat) : Json :=
  Json.mkObj [
    ("schema", .str "lean-native.telemetry.v1"),
    ("event_id", .str s!"lean-native-{eventId}"),
    ("tool_or_pass", .str "build-exe"),
    ("backend", .str r.mode.asString),
    ("elapsed_ms", toJson elapsedMs),
    ("compiled_count", toJson r.compiledDecls.length),
    ("proved_count", toJson r.provedDecls.length),
    ("fallback_count", toJson r.fallbackDecls.length)]

/-- Pass authorization on stdin, disable curl startup files, and never wait for the network. -/
def emit (r : BackendReceipt) (elapsedMs : Nat) : IO Unit := do
  try
    let some cfg ← loadConfig | return
    let event := payload r elapsedMs (← IO.rand 0 (2^128 - 1))
    let child ← IO.Process.spawn {
      cmd := "curl"
      args := #["-q", "--silent", "--max-time", "2", "--proto", "=https,http", "--globoff",
        "--header", "Content-Type: application/json", "--header", "@-",
        "--data-binary", event.compress, "--url", cfg.endpoint]
      stdin := .piped, stdout := .null, stderr := .null, setsid := true }
    unless cfg.token.isEmpty do
      child.stdin.putStrLn s!"Authorization: Bearer {cfg.token}"
      child.stdin.flush
  catch _ => pure ()

end LeanNative.Driver.Telemetry
