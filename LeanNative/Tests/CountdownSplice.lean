import LeanNative.Backend.CountdownSplice
import LeanNative.Backend.LLVMAst.Parse
import LeanNative.Backend.CountdownSlow

namespace LeanNative.CountdownSplice.Tests

open LeanNative.Backend.TargetIR
open LeanNative.Backend.LLVMAst
open LeanNative.Countdown

-- Synthetic neighbours exercise exact module preservation.

private def i64t : LLVMType := .int .i64
private def entryB : LLVMBlock :=
  { label := "entry", body := [.ptrtoint "t0" 0 (.reg "p") .i64], term := .br "join" }
private def joinB : LLVMBlock :=
  { label := "join", phis := [{ dst := "addr", ty := i64t, incomings := [(.reg "t0", "entry")] }]
    body := [.add "sum" .none .i64 (.reg "addr") (.reg "seed")]
    term := .ret (some (i64t, .reg "sum")) }
private def target : LLVMFn :=
  { name := "f", retTy := i64t, params := [{ name := "p", ty := .ptr 0 }, { name := "seed", ty := i64t }]
    blocks := [entryB, joinB] }
private def before : LLVMFn :=
  { name := "g", retTy := i64t, params := [{ name := "x", ty := i64t }]
    blocks := [{ label := "entry", body := [.call (some "r") i64t "lean_inc_x" [(i64t, .reg "x")]]
                 term := .ret (some (i64t, .reg "r")) }] }
private def after : LLVMFn :=
  { name := "h", retTy := .void, params := [], blocks := [{ label := "entry", term := .ret none }] }
private def orig : LLVMModule :=
  { dataLayout := "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128", triple := "x86_64-unknown-linux-gnu"
    globals := [{ name := "k", ty := i64t, init := some (c64 7), align := 8 }]
    externs := [{ name := "lean_inc_x", retTy := i64t, paramTys := [i64t] }]
    fns := [before, target, after] }
private def stepAdd : WordExpr := .add .acc .pred

private def out : LLVMModule := (splice orig "f" true stepAdd).1

#guard (splice orig "f" true stepAdd).2 == none
#guard checkModule orig "f" true stepAdd out
#guard PP.ppFn out.fns[0]! == PP.ppFn before && PP.ppFn out.fns[2]! == PP.ppFn after
#guard out.fns.length == 3 && out.fns.map (·.name) == ["g", "f", "h"]
#guard out.fns[0]! == before && out.fns[2]! == after
#guard (out.fns[1]!.blocks.map (·.label)).take 5 == ["cd.entry", "cd.odd", "cd.loop", "cd.body", "cd.exit"]
#guard out.fns[1]!.blocks.drop 5 == target.blocks
#guard out.fns[1]!.params == target.params
#guard { out with fns := [] } == { orig with fns := [] }
#guard PP.ppModule out != PP.ppModule orig

-- Mutations of the candidate must fail the structural check.
private def onTarget (m : LLVMModule) (g : LLVMFn → LLVMFn) : LLVMModule :=
  { m with fns := m.fns.map fun f => if f.name == "f" then g f else f }
private def onBlocks (m : LLVMModule) (g : LLVMBlock → LLVMBlock) : LLVMModule :=
  onTarget m fun f => { f with blocks := f.blocks.map g }
private def rejects (cand : LLVMModule) : Bool := !checkModule orig "f" true stepAdd cand

#guard rejects { out with dataLayout := "e-m:e-i64:32" }
#guard rejects { out with triple := "aarch64-unknown-linux-gnu" }
#guard rejects { out with fns := out.fns.reverse }
#guard rejects { out with globals := [] }
#guard rejects { out with externs := out.externs ++ [{ name := "extra", retTy := .void, paramTys := [] }] }
#guard rejects { out with externs := [] }
#guard rejects { out with fns := out.fns.map fun f => if f.name == "h" then
  { f with blocks := [{ label := "entry", term := .unreachable }] } else f }
#guard rejects (splice orig "f" true (.xor .acc .pred)).1
#guard !checkModule orig "f" true (.xor .acc .pred) out
#guard rejects (onBlocks out fun b => { b with body := b.body.map fun
  | .icmp d .ne t a c => .icmp d .eq t a c
  | i => i })
#guard rejects (onBlocks out fun b => { b with term := match b.term with
  | .condBr c "cd.odd" "entry" => .condBr c "entry" "cd.odd"
  | t => t })
#guard rejects (onTarget out fun f => { f with params := f.params.reverse })
#guard rejects (onTarget out fun f => { f with blocks := f.blocks.drop 5 })
#guard rejects (onTarget out fun f => { f with name := "f2" })
#guard rejects orig
#guard !checkModule orig "f" false stepAdd out

-- Refusals return the unchanged original module with an explicit reason.
private def refuses (m : LLVMModule) (sym : GlobalSym) (eligible : Bool) (r : Refusal) : Bool :=
  splice m sym eligible stepAdd == (m, some r)

#guard refuses { orig with triple := "aarch64-unknown-linux-gnu" } "f" true .ineligible
#guard refuses { orig with dataLayout := orig.dataLayout ++ "-ni:1" } "f" true .ineligible
#guard refuses { orig with dataLayout := "" } "f" true .ineligible
#guard refuses orig "f" false .ineligible
#guard refuses orig "missing" true .missingSymbol
#guard refuses orig "lean_inc_x" true .missingSymbol
#guard refuses { orig with fns := orig.fns ++ [target] } "f" true .duplicateSymbol
#guard refuses { orig with globals := orig.globals ++ [{ name := "f", ty := i64t }] } "f" true .duplicateSymbol
#guard refuses { orig with externs := orig.externs ++ [{ name := "f", retTy := i64t, paramTys := [] }] }
  "f" true .duplicateSymbol
#guard refuses { orig with externs := orig.externs ++ orig.externs } "f" true .duplicateSymbol
#guard refuses { orig with globals := [{ name := "g", ty := i64t }] } "f" true .duplicateSymbol
private def swapped : LLVMModule := onTarget orig fun f => { f with params := f.params.reverse }
#guard refuses swapped "f" true (.template .unsupportedSignature)
#guard refuses (onTarget orig fun f => { f with cc := .fastcc }) "f" true (.template .unsupportedSignature)
#guard refuses (onTarget orig fun f => { f with retTy := .int .i32 }) "f" true (.template .unsupportedSignature)
#guard refuses (onTarget orig fun f => { f with retExtAttr := some .signext }) "f" true
  (.template .unsupportedAttributes)
#guard refuses (onTarget orig fun f => { f with blocks := f.blocks.reverse }) "f" true
  (.template .noncanonicalEntry)
#guard PP.ppModule (splice orig "f" false stepAdd).1 == PP.ppModule orig


-- Selected definition and its declarations from the hybrid output at 66fc9764.
private def captured : String := r#"target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"
declare ptr @lean_native_rt_box(i64)
declare void @lean_native_rt_dec(ptr)
declare zeroext i8 @lean_native_rt_nat_dec_eq(ptr, ptr)
declare ptr @lean_native_rt_nat_sub(ptr, ptr)
declare i64 @lean_native_rt_uint64_of_nat(ptr)
define ccc i64 @l_runLoop(ptr %v0_0, i64 %v1_1) {
entry:
  %v2_2 = call ptr @lean_native_rt_box(i64 0)
  %v3_3 = call zeroext i8 @lean_native_rt_nat_dec_eq(ptr %v0_0, ptr %v2_2)
  %t4 = icmp eq i8 %v3_3, 1
  br i1 %t4, label %b0, label %b1
b0:
  call void @lean_native_rt_dec(ptr %v0_0)
  ret i64 %v1_1
b1:
  %t5 = icmp eq i8 %v3_3, 0
  br i1 %t5, label %b2, label %b3
b2:
  %v4_6 = call ptr @lean_native_rt_box(i64 1)
  %v5_7 = call ptr @lean_native_rt_nat_sub(ptr %v0_0, ptr %v4_6)
  call void @lean_native_rt_dec(ptr %v0_0)
  %v6_8 = call i64 @lean_native_rt_uint64_of_nat(ptr %v5_7)
  %v7_9 = add i64 %v1_1, %v6_8
  %t10 = and i64 3, 63
  %t11 = shl i64 %v7_9, %t10
  %t12 = and i64 2, 63
  %t13 = shl i64 %t11, %t12
  %v10_14 = xor i64 %v1_1, %t13
  %v11_15 = call i64 @l_runLoop(ptr %v5_7, i64 %v10_14)
  ret i64 %v11_15
b3:
  unreachable
}"#

private def recursiveControls : Bool := Id.run do
  let some m := parseModule captured | return false
  if PP.ppModule m != captured then return false
  let sym := "l_runLoop"
  let step : WordExpr := .xor .acc (.shl (.shl (.add .acc .pred) (.lit 3)) (.lit 2))
  let (cand, none) := splice m sym true step | return false
  let some fn := selected cand sym | return false
  let mutate := fun (args : List (LLVMType × Operand)) =>
    replaceFn cand sym { fn with blocks := fn.blocks.map fun b =>
      { b with body := b.body.map fun
        | .call d t "l_runLoop" _ cc ext attrs => .call d t sym args cc ext attrs
        | i => i } }
  -- Same signature, wrong live pointer, then wrong accumulator, then ill-typed swap.
  let badPtr := mutate [(.ptr 0, .reg "v0_0"), (i64t, .reg "v10_14")]
  let badAcc := mutate [(.ptr 0, .reg "v5_7"), (i64t, .reg "v1_1")]
  let swappedArgs := mutate [(i64t, .reg "v10_14"), (.ptr 0, .reg "v5_7")]
  let some parsed := parseModule (PP.ppModule cand) | return false
  return decide (parsed = cand) && checkModule m sym true step parsed &&
    [badPtr, badAcc, swappedArgs].all (fun bad => !checkModule m sym true step bad)

#guard recursiveControls
#guard rejects (onBlocks out fun b => { b with body := b.body.map fun
  | .and_ "cd.tag" w x _ => .and_ "cd.tag" w x (c64 2)
  | i => i })

-- Independent slow-function validator on the same captured fixture.
private def slowStep : WordExpr := .xor .acc (.shl (.shl (.add .acc .pred) (.lit 3)) (.lit 2))
private def slowFn : LLVMFn := ((parseModule captured).bind (selected · "l_runLoop")).getD default
private def slowIs (fn : LLVMFn) (r : CountdownSlow.Reject) (step : WordExpr := slowStep) : Bool :=
  match CountdownSlow.validate fn step with
  | .error e => e == r
  | .ok _ => false
private def slowOk (fn : LLVMFn) (step : WordExpr := slowStep) : Bool :=
  match CountdownSlow.validate fn step with
  | .ok _ => true
  | .error _ => false
private def onBody (fn : LLVMFn) (l : BlockLabel) (g : List LLVMInstr → List LLVMInstr) : LLVMFn :=
  { fn with blocks := fn.blocks.map fun b => if b.label == l then { b with body := g b.body } else b }
private def mapInstr (fn : LLVMFn) (g : LLVMInstr → LLVMInstr) : LLVMFn :=
  { fn with blocks := fn.blocks.map fun b => { b with body := b.body.map g } }
private def instrs (fn : LLVMFn) : Nat := fn.blocks.foldl (fun n b => n + b.body.length) 0
private def selfCall (step : Operand) : LLVMInstr :=
  .call (some "v11_15") i64t "l_runLoop" [(.ptr 0, .reg "v5_7"), (i64t, step)]

#guard CountdownSlow.maxInstrs == 64 && CountdownSlow.maxNodes == 64
#guard slowFn.name == "l_runLoop" && instrs slowFn == 16
-- Actual positive.
#guard slowOk slowFn
-- Wrong step: wrong literal, swapped recovered operands, different operator.
#guard slowIs slowFn .arithmetic (.xor .acc (.shl (.shl (.add .acc .pred) (.lit 3)) (.lit 1)))
#guard slowIs slowFn .arithmetic (.xor .acc (.shl (.shl (.add .pred .acc) (.lit 3)) (.lit 2)))
#guard slowIs slowFn .arithmetic (.add .acc (.shl (.shl (.add .acc .pred) (.lit 3)) (.lit 2)))
-- Wrong shift mask: width, constant type, and value.
#guard slowIs (mapInstr slowFn fun | .and_ d .i64 x _ => .and_ d .i64 x (.constInt .i32 63) | i => i) .arithmetic
#guard slowIs (mapInstr slowFn fun | .and_ d .i64 x m => .and_ d .i32 x m | i => i) .arithmetic
#guard slowIs (mapInstr slowFn fun | .and_ d .i64 x _ => .and_ d .i64 x (c64 31) | i => i) .arithmetic
#guard slowIs (mapInstr slowFn fun | .shl d f .i64 x a => .shl d f .i32 x a | i => i) .arithmetic
-- `nat_dec_eq` must carry exactly `zeroext`; other runtime calls must carry none.
#guard slowIs (mapInstr slowFn fun
  | .call d t "lean_native_rt_nat_dec_eq" as cc _ ea => .call d t "lean_native_rt_nat_dec_eq" as cc none ea
  | i => i) .badAttribute
#guard slowIs (mapInstr slowFn fun
  | .call d t "lean_native_rt_nat_dec_eq" as cc _ ea => .call d t "lean_native_rt_nat_dec_eq" as cc (some .signext) ea
  | i => i) .badAttribute
#guard slowIs (mapInstr slowFn fun
  | .call d t "lean_native_rt_nat_dec_eq" as _ r ea => .call d t "lean_native_rt_nat_dec_eq" as .fastcc r ea
  | i => i) .badAttribute
#guard slowIs (mapInstr slowFn fun
  | .call d t "lean_native_rt_uint64_of_nat" as cc _ ea => .call d t "lean_native_rt_uint64_of_nat" as cc (some .zeroext) ea
  | i => i) .badAttribute

private def fastCallIn (label symbol : String) : LLVMFn :=
  onBody slowFn label fun body => body.map fun
    | .call d t name args cc r ea =>
      .call d t name args (if name == symbol then .fastcc else cc) r ea
    | i => i

#guard slowIs (fastCallIn "entry" "lean_native_rt_box") .badAttribute
#guard slowIs (fastCallIn "b2" "lean_native_rt_box") .badAttribute
#guard slowIs (fastCallIn "b2" "lean_native_rt_nat_sub") .badAttribute
#guard slowIs (fastCallIn "b2" "lean_native_rt_dec") .badAttribute

-- Check the actual release call attributes in the zero arm.
private def zeroRelease (cc : CallingConv) (ret : Option ParamAttr)
    (args : List (Option ParamAttr)) : LLVMFn :=
  onBody slowFn "b0" fun _ =>
    [.call none .void "lean_native_rt_dec" [(.ptr 0, .reg "v0_0")] cc ret args]
#guard slowOk (zeroRelease .ccc none [])
#guard slowIs (zeroRelease .fastcc none []) .badAttribute
#guard slowIs (zeroRelease .ccc (some .zeroext) []) .badAttribute
#guard slowIs (zeroRelease .ccc none [some .signext]) .badAttribute
#guard slowIs (onBody slowFn "b0" fun is => is ++ is) .shape
#guard slowIs (mapInstr slowFn fun
  | .add "v7_9" f w _ b => .add "v7_9" f w (.reg "t11") b
  | i => i) .dangling
private def invertBranch (label : BlockLabel) : LLVMFn :=
  { slowFn with blocks := slowFn.blocks.map fun b =>
    if b.label != label then b else
      match b.term with
      | .condBr c t f => { b with term := .condBr c f t }
      | _ => b }
#guard slowIs (invertBranch "entry") .shape
#guard slowIs (invertBranch "b1") .shape

-- Wrong release: wrong object, missing release, release moved after the conversion.
#guard slowIs (onBody slowFn "b2" fun is => is.map fun
  | .call none .void "lean_native_rt_dec" _ => .call none .void "lean_native_rt_dec" [(.ptr 0, .reg "v4_6")]
  | i => i) .dangling
#guard slowIs (onBody slowFn "b0" fun _ => [.call none .void "lean_native_rt_dec" [(.ptr 0, .reg "v2_2")]]) .dangling
#guard slowIs (onBody slowFn "b0" fun _ => []) .shape
#guard slowIs (onBody slowFn "b0" fun _ => [.call none .void "lean_native_rt_dec" [(i64t, .reg "v0_0")]]) .order
#guard slowIs (onBody slowFn "b2" fun is => is.take 2 ++ [is[3]!, is[2]!] ++ is.drop 4) .order
-- Swapped operands: scalar, `nat_sub`, `nat_dec_eq`, and self-call arguments.
#guard slowIs (mapInstr slowFn fun | .add "v7_9" f w a b => .add "v7_9" f w b a | i => i) .arithmetic
#guard slowIs (mapInstr slowFn fun
  | .call d t "lean_native_rt_nat_sub" [a, b] cc r ea => .call d t "lean_native_rt_nat_sub" [b, a] cc r ea
  | i => i) .dangling
#guard slowIs (mapInstr slowFn fun
  | .call d t "lean_native_rt_nat_dec_eq" [a, b] cc r ea => .call d t "lean_native_rt_nat_dec_eq" [b, a] cc r ea
  | i => i) .dangling
#guard slowIs (mapInstr slowFn fun
  | .call d t "l_runLoop" [a, b] cc r ea => .call d t "l_runLoop" [b, a] cc r ea
  | i => i) .selfArgs
-- Duplicate SSA names, including parameters and the self-call result.
#guard slowIs (mapInstr slowFn fun | .add "v7_9" f w a b => .add "v2_2" f w a b | i => i) .shadow
#guard slowIs (mapInstr slowFn fun | .xor "v10_14" w a b => .xor "v1_1" w a b | i => i) .shadow
#guard slowIs (mapInstr slowFn fun
  | .call (some "v11_15") t c as cc r ea => .call (some "t13") t c as cc r ea
  | i => i) .shadow
#guard slowIs { slowFn with params := slowFn.params.map fun p => { p with name := "v0_0" } } .shadow
-- SSA name aliasing a block label, and the reserved prefix.
#guard slowIs (mapInstr slowFn fun | .add "v7_9" f w a b => .add "b2" f w a b | i => i) .shadow
#guard slowIs (mapInstr slowFn fun | .add "v7_9" f w a b => .add "cd.x" f w a b | i => i) .shadow
#guard slowIs { slowFn with params := slowFn.params.map fun p =>
  if p.name == "v1_1" then { p with name := "entry" } else p } .shadow
-- Unsupported flags and attributes.
#guard slowIs (mapInstr slowFn fun | .add d _ w a b => .add d .nsw w a b | i => i) .arithmetic
#guard slowIs (mapInstr slowFn fun | .shl d _ w a b => .shl d .nuw w a b | i => i) .arithmetic
#guard slowIs (mapInstr slowFn fun
  | .call d t "l_runLoop" as _ r ea => .call d t "l_runLoop" as .fastcc r ea | i => i) .badAttribute
#guard slowIs (mapInstr slowFn fun
  | .call d t "l_runLoop" as cc _ ea => .call d t "l_runLoop" as cc (some .signext) ea | i => i) .badAttribute
#guard slowIs (mapInstr slowFn fun
  | .call d t "l_runLoop" as cc r _ => .call d t "l_runLoop" as cc r [none, some .zeroext] | i => i) .badAttribute
#guard slowIs { slowFn with cc := .fastcc } .badAttribute
#guard slowIs { slowFn with retExtAttr := some .signext } .badAttribute
-- Wrong recursive call return width, and wrong `ret` width.
#guard slowIs (mapInstr slowFn fun
  | .call d _ "l_runLoop" as cc r ea => .call d (.int .i32) "l_runLoop" as cc r ea | i => i) .order
#guard slowIs { slowFn with blocks := slowFn.blocks.map fun b =>
  if b.label == "b2" then { b with term := .ret (some (.int .i32, .reg "v11_15")) } else b } .dangling
-- Foreign recursive callee.
#guard slowIs (mapInstr slowFn fun
  | .call d t "l_runLoop" as cc r ea => .call d t "l_other" as cc r ea | i => i) .foreign
-- Missing predecessor: no conversion, no `nat_sub`, or the live object passed instead.
#guard slowIs (onBody slowFn "b2" fun is => is.take 3 ++ is.drop 4) .order
#guard slowIs (onBody slowFn "b2" fun is => is.take 1 ++ is.drop 2) .order
#guard slowIs (mapInstr slowFn fun
  | .call d t "l_runLoop" [(pt, _), b] cc r ea => .call d t "l_runLoop" [(pt, .reg "v0_0"), b] cc r ea
  | i => i) .selfArgs
-- Poison and undef operands.
#guard slowIs (mapInstr slowFn fun | .xor d w _ b => .xor d w .poison b | i => i) .poison
#guard slowIs (mapInstr slowFn fun | .shl "t11" f w _ b => .shl "t11" f w .constUndef b | i => i) .poison
#guard slowIs (mapInstr slowFn fun | .and_ "t10" w _ m => .and_ "t10" w .poison m | i => i) .poison
#guard slowIs (mapInstr slowFn fun
  | .call d t "l_runLoop" [a, (st, _)] cc r ea => .call d t "l_runLoop" [a, (st, .poison)] cc r ea
  | i => i) .poison
#guard slowIs (mapInstr slowFn fun | .and_ d w x _ => .and_ d w x .poison | i => i) .arithmetic

-- Exactly 64 instructions are admitted; 65 are refused before any block is examined.
private def padded (k : Nat) : LLVMFn :=
  onBody slowFn "b2" fun is =>
    is.take 4 ++ (List.range k).map (fun i => .add s!"pad{i}" .none .i64 (c64 0) (c64 0)) ++ is.drop 4
#guard instrs (padded 48) == 64 && slowOk (padded 48)
#guard instrs (padded 49) == 65 && slowIs (padded 49) .budget

-- A linear tree of 63 nodes is admitted; 65 nodes is refused (trees have odd size).
private def chainExpr : Nat → WordExpr
  | 0 => .acc
  | k + 1 => .add (chainExpr k) (.lit 0)
private def chainReg (k : Nat) : Operand := if k == 0 then .reg "v1_1" else .reg s!"c{k}"
private def chainFn (k : Nat) (tail : List LLVMInstr) (step : Operand) : LLVMFn :=
  onBody slowFn "b2" fun is => is.take 4 ++
    (List.range k).map (fun i => .add s!"c{i+1}" .none .i64 (chainReg i) (c64 0)) ++ tail ++ [selfCall step]
#guard slowOk (chainFn 31 [] (chainReg 31)) (chainExpr 31)
#guard slowIs (chainFn 32 [] (chainReg 32)) .budget (chainExpr 32)
#guard instrs (chainFn 32 [] (chainReg 32)) < CountdownSlow.maxInstrs
-- The same boundary through `shl`: 1 + 61 + 1 nodes admitted, 1 + 63 + 1 refused.
#guard slowOk (chainFn 30 [.and_ "m" .i64 (c64 1) (c64 63), .shl "s" .none .i64 (chainReg 30) (.reg "m")]
  (.reg "s")) (.shl (chainExpr 30) (.lit 1))
#guard slowIs (chainFn 31 [.and_ "m" .i64 (c64 1) (c64 63), .shl "s" .none .i64 (chainReg 31) (.reg "m")]
  (.reg "s")) .budget (.shl (chainExpr 31) (.lit 1))

-- Shared SSA names: cached sizes double; 63 nodes from five instructions, 127 refused.
private def dupExpr : Nat → WordExpr
  | 0 => .acc
  | k + 1 => .add (dupExpr k) (dupExpr k)
private def dupReg (k : Nat) : Operand := if k == 0 then .reg "v1_1" else .reg s!"d{k}"
private def dupFn (k : Nat) : LLVMFn :=
  onBody slowFn "b2" fun is => is.take 4 ++
    (List.range k).map (fun i => .add s!"d{i+1}" .none .i64 (dupReg i) (dupReg i)) ++ [selfCall (dupReg k)]
#guard slowOk (dupFn 5) (dupExpr 5)
#guard slowIs (dupFn 6) .budget (dupExpr 6)

end LeanNative.CountdownSplice.Tests
