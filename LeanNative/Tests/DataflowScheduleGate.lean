import LeanNative.Driver.Optimize

namespace LeanNative.Tests.DataflowSchedule
open LeanNative.Driver.Optimize

/-- Consume one warmup quartet followed by eleven measured quartets per W. -/
def reportGates (csv : String) : IO Unit := do
  let mut rows := csv.trimAscii.toString.splitOn "\n"
  for w in [1:17] do
    let mut samples : Array (List Nat) := #[[], [], [], []]
    let mut workOK := true
    let mut digestOK := true
    let mut errors := 0
    for i in [:12] do
      for label in ["aa1", "aa2", "abRef", "abOpt"], j in [:4] do
        let row :: tail := rows | throw (IO.userError "missing sample")
        rows := tail
        let [worker, iter, kind, ns, units, digest] := row.splitOn "," |
          throw (IO.userError "bad CSV")
        unless worker == toString w && iter == toString i && kind == label do
          throw (IO.userError "unexpected sample order")
        let some t := ns.toNat? | throw (IO.userError "invalid time")
        workOK := workOK && units == "4194304"
        digestOK := digestOK && digest == "6148905895144194048"
        if units != "4194304" || digest != "6148905895144194048" then errors := errors + 1
        if i > 0 then samples := samples.modify j (t :: ·)
    let [a,b,r,o] := samples.toList.map medianNat | throw (IO.userError "missing median")
    let spread := absDiffNat a b * 1000 / max 1 (min a b)
    let gain := (r - o) * 1000 / max 1 r
    let runs := samples[0]!.length
    let gate := benchmarkGate ⟨runs, samples[1]!.length, samples[3]!.length, errors,
      workOK, digestOK, gain, spread⟩
    IO.println s!"{w},{runs},{a},{b},{r},{o},{spread},{gain},{errors},{gate.runsOk},{gate.passed},{gate.reason}"
  unless rows.isEmpty do throw (IO.userError "unexpected extra rows")

end LeanNative.Tests.DataflowSchedule
