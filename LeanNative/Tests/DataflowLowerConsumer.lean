import LeanNative.Tests.DataflowLowerTests

/-! Independent test consumer. Translate the emitted closed LNIR0 subset to
C labels and unsigned operations. Reject unknown instructions and shapes.
This file has no driver or runtime registration. -/

namespace LeanNative.Tests.DataflowLower

open LeanNative.Dataflow LeanNative.IR.LNIR0 LeanNative.Backend.SimdLower
open LeanNative.Certs.F2Simd LeanNative.Driver.Optimize

def scalarC : Nat → Code → Option String
  | 0, _ => none
  | k+1, c => do
    match c with
    | .jp 0 ps body entry =>
      if ps != loopParams then none else
        return (← scalarC k entry) ++ "header: " ++ (← scalarC k body)
    | .jmp 0 [i,z] => return s!"i=v[{i}]; z=v[{z}]; v[0]=i; v[1]=z; goto header;\n"
    | .letLit dst (.scalar .i64) (.word .i64 bits) next =>
      return s!"v[{dst}]={bits.toNat}ULL;\n" ++ (← scalarC k next)
    | .letOp dst (.scalar .i64) op [x,y] next =>
      let symbol ← match op with
        | .mul .i64 => some "*"
        | .add .i64 => some "+"
        | _ => none
      let count := if symbol == "*" then "++work;" else ""
      return s!"v[{dst}]=v[{x}]{symbol}v[{y}];{count}\n" ++ (← scalarC k next)
    | .guard (.wordUlt .i64 x y) yes no =>
      return s!"if(v[{x}]<v[{y}])" ++ "{\n" ++ (← scalarC k yes) ++ "}else{\n" ++
        (← scalarC k no) ++ "}\n"
    | .ret id => return "return (Result){v[" ++ toString id ++ "],work};\n"
    | _ => none

def scalarFn (name : String) (c : Code) : Option String := do
  return "static __attribute__((noipa)) Result " ++ name ++
    "(void){U v[9],i,z,work=0;\n" ++ (← scalarC 32 c) ++ "}\n"

def vectorC (v : VectorLoop) : Option String := do
  let [.vbin dst .mul 4 .i64 (.reg a) (.reg b)] := v.instrs | none
  if dst != outReg || a != aReg || b != bReg || v.lanes != 4 || !f2LaneCert v.route then none
  let indices := (List.range v.lanes).map fun j => s!"i+{getLane 2 v.route j}"
  return "typedef U V __attribute__((vector_size(32)));\n" ++
    "__attribute__((noipa)) Result target(void){\n" ++
    s!"U i=0,z={v.init}ULL,n={v.n}ULL,work=0;\n" ++
    "for(;n-i>=4;i+=4){V a={" ++ String.intercalate "," indices ++ "},b=a,out=a*b;\n" ++
    "for(int j=0;j<4;j++)z+=out[j]; work+=4;}\n" ++
    "for(;i<n;i++){z+=i*i;work++;}return (Result){z,work};}\n"

def workersC (seed : UInt64) (ds : List ChunkDesc) : Option String := do
  let names := ds.zipIdx.map fun (_,i) => s!"worker{i}"
  let fs ← ds.zipIdx.mapM fun (d,i) => scalarFn s!"worker{i}" d.body
  return String.join fs ++
    "static Result (*jobs[])(void)={" ++ String.intercalate "," names ++ "};\n" ++
    "enum {N=sizeof jobs/sizeof jobs[0]}; static Result results[N];\n" ++
    "static void *launch(void *arg){size_t i=(size_t)arg;results[i]=jobs[i]();return NULL;}\n" ++
    "__attribute__((noipa)) Result target(void){pthread_t threads[N];Result r={" ++
    toString seed ++ "ULL,0};\n" ++
    "for(size_t i=0;i<N;i++)if(pthread_create(&threads[i],NULL,launch,(void*)i))abort();\n" ++
    "for(int i=0;i<N;i++){if(pthread_join(threads[i],NULL))abort();\n" ++
    "r.digest+=results[i].digest;r.work+=results[i].work;}return r;}\n"

def emit (kind : String) (n : UInt64) : Option String := do
  let p := plan n 0
  match kind with
  | "seq" =>
    let .sequential c := lowerChecked original p {} wide .seq | none
    if c == original then none else scalarFn "target" c
  | "multi" =>
    let .multicore _ seed ds := lowerChecked original p {} wide (.parChunked 4) | none
    workersC seed ds
  | "simd" =>
    let .simd _ v := lowerSimd original p {} wide 4 | none
    vectorC v
  | _ => none

-- Exercise the consumer boundary when CI builds LeanNativeTests.
#guard [0,3,4,7].all fun n => (emit "simd" n).isNone
#guard [8,9,10,11].all fun n => (emit "simd" n).isSome
#guard (vectorC ⟨9,0,4,identityRoute,lanewiseInstrs .add .i64 4⟩).isNone
#guard (vectorC ⟨9,0,4,identityRoute ^^^ 1,lanewiseInstrs .mul .i64 4⟩).isNone

end LeanNative.Tests.DataflowLower

open LeanNative.Tests.DataflowLower LeanNative.Driver.Optimize

def main (args : List String) : IO Unit := do
  match args with
  | ["gate",aa,ab,errors,work,digest,gain,spread] =>
    let g := benchmarkGate ⟨min aa.toNat! ab.toNat!, aa.toNat!, ab.toNat!, errors.toNat!,
      work == "1", digest == "1", gain.toNat!, spread.toNat!⟩
    IO.println s!"{g.passed} {g.reason}"
  | [kind,n] =>
    let some src := emit kind n.toNat!.toUInt64 | throw (IO.userError "unsupported artifact")
    IO.print src
  | _ => throw (IO.userError "expected target and size or gate inputs")
