/-!
# Wave 1 row programs (`LeanNative.Driver.Wave1Rows`)

One `main` program per Wave 1 coverage row. `lean-native self-test` builds each with
`--backend=hybrid`, runs it, and checks that

* stdout equals `expected`, the output of `lean --run` on the same source (bit for bit),
* every fallback declaration is the stock `_lean_main` entry or listed in `allowedFallbacks`,
* the emitted `.ll` calls every symbol in `requiredCalls`, so the row exercises its constructs.
-/

namespace LeanNative.Driver.Wave1Rows

structure Row where
  name : String
  description : String
  source : String
  expected : String
  requiredCalls : List String
  allowedFallbacks : List String

def r1 : Row where
  name := "R1"
  description := "closures: pap / fvar under, exact and over application"
  source := "\
    @[noinline] def mix3 (a b c : UInt64) : UInt64 := (a * (31 : UInt64) + b) ^^^ (c <<< (3 : UInt64))\n\
    @[noinline] def apply1 (f : UInt64 → UInt64 → UInt64) (x : UInt64) : UInt64 → UInt64 := f x\n\
    @[noinline] def apply2 (f : UInt64 → UInt64 → UInt64) (x y : UInt64) : UInt64 := f x y\n\
    @[noinline] def pick (x : UInt64) : UInt64 → UInt64 :=\n\
    \x20 if x % 2 == 0 then (· + x) else (· * x)\n\
    -- under: `mix3 a` is a closure needing 2 more arguments; `apply1` supplies 1 and returns a closure.\n\
    @[noinline] def runUnder (a x y : UInt64) : UInt64 := (apply1 (mix3 a) x) y\n\
    -- exact: `apply2` supplies exactly the 2 remaining arguments.\n\
    @[noinline] def runExact (a x y : UInt64) : UInt64 := apply2 (mix3 a) x y\n\
    -- over: `pick` has arity 1 but `apply2` applies it to 2 arguments.\n\
    @[noinline] def runOver (x y : UInt64) : UInt64 := apply2 pick x y\n\
    @[noinline] def mapAll (a : UInt64) (xs : List UInt64) : List UInt64 := xs.map (mix3 a 2)\n\
    def main : IO Unit := do\n\
    \x20 IO.println (runUnder 1 2 3)\n\
    \x20 IO.println (runExact 4 5 6)\n\
    \x20 IO.println s!\"{runOver 4 10} {runOver 3 10}\"\n\
    \x20 IO.println (mapAll 1 [1, 2, 3])\n\
    "
  expected := "\
    57\n\
    177\n\
    14 30\n\
    [41, 49, 57]\n\
    "
  requiredCalls := ["lean_native_rt_alloc_closure", "lean_native_rt_closure_set", "lean_native_rt_apply_2"]
  allowedFallbacks := []

def r2 : Row where
  name := "R2"
  description := "exclusive sets: oset / sset / setTag, scalar fields, Int shims"
  source := "\
    structure S where\n\
    \x20 a : Nat\n\
    \x20 b : UInt64\n\
    \x20 c : Bool\n\
    \x20 u : USize\n\
    \x20 i : Int\n\
    @[noinline] def step (s : S) (n : Nat) : S :=\n\
    \x20 { s with a := s.a + n, b := s.b + n.toUInt64, c := !s.c, u := s.u + 1, i := s.i - (n : Int) * 3 }\n\
    def loop : Nat → S → S\n\
    \x20 | 0, s => s\n\
    \x20 | n + 1, s => loop n (step s n)\n\
    inductive St where\n\
    \x20 | A (n : Nat) (u : UInt64)\n\
    \x20 | B (n : Nat) (u : UInt64)\n\
    def loop2 : Nat → St → St\n\
    \x20 | 0, s => s\n\
    \x20 | n + 1, .A k u => loop2 n (.B (k + 1) u)\n\
    \x20 | n + 1, .B k u => loop2 n (.A k (u + 1))\n\
    @[noinline] def intOps (x y : Int) : Int := (x * y - x / 3 + y % 5) - (-x) + Int.tdiv x y + Int.tmod x y\n\
    @[noinline] def stNum : St → Nat\n\
    \x20 | .A n u => n + u.toNat\n\
    \x20 | .B n u => n * 2 + u.toNat\n\
    def main : IO Unit := do\n\
    \x20 let s := loop 100 { a := 0, b := 1, c := false, u := 0, i := 5 }\n\
    \x20 IO.println s!\"{s.a} {s.b} {s.c} {s.u.toNat} {s.i}\"\n\
    \x20 IO.println (stNum (loop2 101 (.A 0 0)))\n\
    \x20 IO.println s!\"{intOps (-17) 5} {intOps 23 (-4)} {Int.natAbs (-9)} {decide ((-3 : Int) ≤ 2)}\"\n\
    "
  expected := "\
    4950 4951 false 100 -14845\n\
    152\n\
    -101 -77 9 true\n\
    "
  requiredCalls := ["lean_native_rt_ctor_set_uint64", "lean_native_rt_ctor_set_usize", "lean_native_rt_ctor_set_tag", "lean_native_rt_int_sub", "lean_native_rt_int_ediv"]
  allowedFallbacks := ["l_St_ctorIdx___impl"]

def r3 : Row where
  name := "R3"
  description := "ByteArray / Array slices and push, ByteArray.empty, closed string constants"
  source := "\
    @[noinline] def greet (n : Nat) : String := \"hello-\" ++ toString n ++ \"-world\"\n\
    @[noinline] def baBuild (n : Nat) : ByteArray :=\n\
    \x20 (List.range n).foldl (fun ba i => ba.push (UInt8.ofNat (i * 7))) ByteArray.empty\n\
    @[noinline] def baSum (ba : ByteArray) (i acc : Nat) : Nat :=\n\
    \x20 if h : i < ba.size then baSum ba (i + 1) (acc + (ba.get i h).toNat) else acc\n\
    termination_by ba.size - i\n\
    @[noinline] def arrPush (xs : Array Nat) (n : Nat) : Array Nat := (xs.push n).push (n + 1)\n\
    @[noinline] def arrSlice (xs : Array Nat) : Array Nat := xs.extract 1 3\n\
    @[noinline] def baSlice (ba : ByteArray) : ByteArray := ba.extract 2 6\n\
    @[noinline] def utf8Round (s : String) : Nat := (String.fromUTF8! s.toUTF8).length + s.utf8ByteSize\n\
    def main : IO Unit := do\n\
    \x20 IO.println (greet 3)\n\
    \x20 IO.println (baSum (baBuild 50) 0 0)\n\
    \x20 IO.println (arrPush #[1, 2] 5)\n\
    \x20 IO.println (arrSlice #[10, 20, 30, 40])\n\
    \x20 IO.println (baSlice (baBuild 10)).toList\n\
    \x20 IO.println (utf8Round \"héllo\")\n\
    "
  expected := "\
    hello-3-world\n\
    5247\n\
    #[1, 2, 5, 6]\n\
    #[20, 30]\n\
    [14, 21, 28, 35]\n\
    11\n\
    "
  requiredCalls := ["lean_native_rt_byte_array_push", "lean_native_rt_array_push", "lean_native_rt_string_to_utf8", "__lnir_const_l_ByteArray_empty", "__lnir_const_l_greet___closed__0"]
  allowedFallbacks := []

def r4 : Row where
  name := "R4"
  description := "IO / ST.Ref with lcVoid world erasure"
  source := "\
    @[noinline] def refTwice (x : UInt64) : IO UInt64 := do\n\
    \x20 let r ← IO.mkRef x\n\
    \x20 r.modify (· + 1)\n\
    \x20 r.modify (· * 2)\n\
    \x20 r.get\n\
    @[noinline] def swapRef (x y : Nat) : IO Nat := do\n\
    \x20 let r ← IO.mkRef x\n\
    \x20 let old ← r.swap y\n\
    \x20 return old * 10 + (← r.get)\n\
    @[noinline] def ioLoop : Nat → UInt64 → IO UInt64\n\
    \x20 | 0, acc => pure acc\n\
    \x20 | n + 1, acc => do\n\
    \x20   let r ← IO.mkRef acc\n\
    \x20   r.modify (· + n.toUInt64)\n\
    \x20   ioLoop n (← r.get)\n\
    @[noinline] def stSum (xs : List Nat) : Nat := runST fun σ => do\n\
    \x20 let r : ST.Ref σ Nat ← ST.mkRef 0\n\
    \x20 for x in xs do r.modify (· + x)\n\
    \x20 r.get\n\
    def main : IO Unit := do\n\
    \x20 IO.println (← refTwice 20)\n\
    \x20 IO.println (← swapRef 3 4)\n\
    \x20 IO.println (← ioLoop 10 0)\n\
    \x20 IO.println (stSum [1, 2, 3, 4])\n\
    \x20 IO.println ((← IO.getEnv \"LEAN_NATIVE_W1_UNSET_VAR\").isNone)\n\
    "
  expected := "\
    42\n\
    34\n\
    45\n\
    10\n\
    true\n\
    "
  requiredCalls := ["lean_native_rt_st_mk_ref", "lean_native_rt_st_ref_take", "lean_native_rt_st_ref_swap", "lean_native_rt_io_getenv"]
  allowedFallbacks := []

def all : List Row := [r1, r2, r3, r4]

end LeanNative.Driver.Wave1Rows
