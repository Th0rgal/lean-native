import LeanNative.Backend.CountdownSplice
import LeanNative.Backend.LLVMAst.Parse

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

end LeanNative.CountdownSplice.Tests
