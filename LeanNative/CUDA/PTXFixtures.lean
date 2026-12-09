import LeanNative.CUDA.Eval
import LeanNative.CUDA.MapLower

/-!
# PTX assembler fixtures (`LeanNative.CUDA.PTXFixtures`)

`emitMapPTXFixtures dir` renders every module of `mapPTXFixtures` with `ppPTXModule` into
`dir/<stem>.ptx`. The CI `cuda-ptxas` job runs it and assembles each file with NVIDIA `ptxas`
(`-arch=sm_70`), so the assembled text is exactly what the lowering emits. This is an
executable check outside the trusted base: it proves nothing, and a pass shows only that the
real assembler accepts the text.
-/

namespace LeanNative.CUDA

/-- Write every `mapPTXFixtures` module to `dir`; exit code `1` if the lowering rejects one. -/
def emitMapPTXFixtures (dir : System.FilePath) : IO UInt32 := do
  IO.FS.createDirAll dir
  for (stem, m?) in mapPTXFixtures do
    let some m := m? | IO.eprintln s!"lowering rejected fixture {stem}"; return 1
    let path := dir / s!"{stem}.ptx"
    IO.FS.writeFile path (ppPTXModule m)
    IO.println path
  return 0

end LeanNative.CUDA
