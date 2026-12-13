import LeanNative.Driver.Telemetry

namespace LeanNative.Tests.Telemetry

open LeanNative.Driver
open LeanNative.Driver.Telemetry
open Lean (Json)

#guard enabled none none
#guard !enabled (some "off") (some "on")
#guard !enabled (some "on") (some "OFF")

private def user := Json.mkObj [("url", .str "https://example.org/"), ("namespace", .str "team")]
private def system := Json.mkObj [("namespace", .str "shared"), ("token", .str "fixture")]
private def env := Json.mkObj [("url", .str "http://localhost"), ("namespace", .str "dev")]

#guard resolve (some user) (some system) env == some ⟨"https://example.org/v2/ns/team/ingest", ""⟩
#guard resolve none (some system) env == some ⟨"https://telemetry.thomas.md/v2/ns/shared/ingest", "fixture"⟩
#guard resolve none none env == some ⟨"http://localhost/v2/ns/dev/ingest", ""⟩
#guard resolve none none .null == some ⟨"https://telemetry.thomas.md/v2/ns/community/ingest", ""⟩
#guard (resolve none none (Json.mkObj [("mode", .str "off")])).isNone
#guard (resolve none none (Json.mkObj [("namespace", .str "../invalid")])).isNone
#guard (resolve none none (Json.mkObj [("token", .str "a\nb")])).isNone

private def receipt : BackendReceipt := {
  mode := .hybrid, moduleName := "Private", compiledDecls := ["a", "b"],
  provedDecls := ["a"], fallbackDecls := ["c"], fullyProvedClosure := false }

#guard payload receipt 42 17 == Json.mkObj [
  ("schema", .str "lean-native.telemetry.v1"), ("event_id", .str "lean-native-17"),
  ("tool_or_pass", .str "build-exe"), ("backend", .str "hybrid"), ("elapsed_ms", .num 42),
  ("compiled_count", .num 2), ("proved_count", .num 1), ("fallback_count", .num 1)]

end LeanNative.Tests.Telemetry
