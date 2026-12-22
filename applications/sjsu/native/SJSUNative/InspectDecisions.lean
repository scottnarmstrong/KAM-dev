/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
import Lean.Replay
import Lean.Util.CollectAxioms
import LeanExport.Parse

/-!
Inspect the actual types of the 800 assumptions in the historical Lean export.
An optional second check replays the proof against a local build of SJSUFull.
Neither pass evaluates the numerical decisions.
-/

public section
namespace SJSUDecisionAudit
open Lean

private abbrev Table := Std.HashMap Name ConstantInfo

private def require (ok : Bool) (msg : String) : IO Unit := do
  unless ok do throw (IO.userError msg)

private def lookup (t : Table) (n : Name) : IO ConstantInfo := do
  let some x := t[n]? | throw (IO.userError s!"missing {n}")
  require (x.name == n && !x.isUnsafe && !x.isPartial) s!"invalid declaration {n}"
  return x

private def theoremAt (t : Table) (n : Name) (ty : Expr) : IO Expr := do
  let .thmInfo x ← lookup t n | throw (IO.userError s!"expected theorem {n}")
  require (x.levelParams.isEmpty && x.type == ty) s!"unexpected theorem type {n}"
  return x.value

private def definitionAt (t : Table) (n : Name) (body : Expr) : IO Unit := do
  let .defnInfo x ← lookup t n | throw (IO.userError s!"expected definition {n}")
  require (x.levelParams.isEmpty && x.value == body) s!"unexpected definition {n}"

private def boolTrue (a : Expr) : Expr :=
  mkApp3 (mkConst `Eq [.succ .zero]) (mkConst `Bool) a (mkConst `Bool.true)

private def number (k : Nat) : Expr :=
  let v := mkRawNatLit k
  mkApp3 (mkConst `OfNat.ofNat [.zero]) (mkConst `Nat) v (mkApp (mkConst `instOfNatNat) v)

private def checkName (k : Nat) : Name :=
  if k < 14 then `SJSUTaylor.checkBlock
  else if k < 16 then `SJSUFlex.Adaptive.checkBlock
  else `SJSUColumns.checkBlock

private def key (rev : Bool) (k : Nat) : String :=
  let front := if rev then "B" else "F"
  front ++ (if k < 10 then "00" else if k < 100 then "0" else "") ++ toString k

private def dataName (rev : Bool) : Name :=
  if rev then `SJSUProof.b else `SJSUProof.f

/-- Check the decision, the proposition it decides and the term eliminating the decision. -/
private def leaf (t : Table) (rev : Bool) (k : Nat) : IO Name := do
  let tag := key rev k
  let ns := if k < 14 then `SJSUProof else `SJSUAdaptive
  let mod := ns.str ("Block" ++ tag)
  let th := ns.str ("block" ++ tag)
  let a := ((`_private ++ mod).num 0) ++ th ++ `_native.native_decide.ax_1_1
  let flag := mkConst (if rev then `Bool.true else `Bool.false)
  let block := mkApp3 (mkConst (checkName k)) flag (number k) (mkConst (dataName rev))
  let p := boolTrue block
  let inst := mkApp2 (mkConst `instDecidableEqBool) block (mkConst `Bool.true)
  let expected := boolTrue (mkApp2 (mkConst `Decidable.decide) p inst)
  let .axiomInfo x ← lookup t a | throw (IO.userError s!"expected a decision for {th}")
  require (x.levelParams.isEmpty && x.type == expected) s!"unexpected decision type {th}"
  let body ← theoremAt t th p
  let proof := mkApp3 (mkConst `of_decide_eq_true) p inst (mkConst a)
  require (body == proof) s!"unexpected block proof {th}"
  return a

private def standard : List Name := [`propext, `Classical.choice, `Quot.sound]

private def completed := `SJSUNative.Through1000000.completed

private def target :=
  boolTrue (mkApp (mkConst `SJSUSchedule.Million.test) (number 400))

private def inputs (t : Table) (root : System.FilePath) (rev : Bool) : IO Unit := do
  let file := if rev then "backward-696d8b15.hex" else "forward-5bbf63cc.hex"
  let value := mkStrLit (← IO.FS.readFile (root / file))
  let field := if rev then "backwardData" else "forwardData"
  let original := (`SJSUProof).str field
  definitionAt t original value
  definitionAt t ((`SJSUSchedule.Million).str field) value
  definitionAt t (dataName rev) (mkApp (mkConst `SJSUProof.checkpoint) (mkConst original))

private def inspect (t : Table) (root : System.FilePath) : IO NameSet := do
  let mut expected : NameSet := .ofList standard
  for rev in [false, true] do
    inputs t root rev
    for k in [:400] do
      let n ← leaf t rev k
      require (!expected.contains n) s!"repeated decision {n}"
      expected := expected.insert n
  let mut count := 0
  for (n, ci) in t do
    if ci matches .axiomInfo _ then
      require (expected.contains n) s!"unexpected assumption {n}"
      count := count + 1
  require (count == 803) "missing assumptions"
  discard <| theoremAt t completed target
  IO.println "Matched 800 decision types, block proofs, both input tables and test 400 = true."
  return expected

private def report (env : Kernel.Environment) (n : Name) (expected : NameSet) : IO Unit := do
  let some (.thmInfo _) := env.find? n | throw (IO.userError s!"no kernel theorem {n}")
  -- Inspect the dependency set of the kernel result in memory.
  let action : CoreM (Array Name) := collectAxioms n
  let ctx : Core.Context := { fileName := "InspectDecisions", fileMap := default }
  let deps ← action.toIO' ctx { env := .ofKernelEnv env }
  let used := NameSet.ofList deps.toList
  require (deps.size == 803 && expected.toList.all used.contains) s!"unexpected dependencies {n}"
  IO.println s!"Kernel accepted {n} with the 3 standard axioms and 800 decisions."

private def attach (env : Kernel.Environment) (expected : NameSet) : IO Unit := do
  for rev in [false, true] do
    let flag := mkConst (if rev then `Bool.true else `Bool.false)
    let text := mkApp (mkConst `SJSUSchedule.Million.input) flag
    let atIndex := mkApp (mkConst `SJSUSchedule.checkpoint) text
    require (Kernel.isDefEqGuarded (.ofKernelEnv env) {} (mkConst (dataName rev)) atIndex)
      s!"different decoded checkpoints for {dataName rev}"
  -- Check each application in the kernel independently of the other three.
  for stem in [`exactOrbit, `physical, `canonical, `noCrossing] do
    let rule := `SJSUSchedule.Million ++ stem
    let some (.thmInfo info) := env.find? rule | throw (IO.userError s!"missing {rule}")
    let .forallE _ premise result _ := info.type | throw (IO.userError s!"rule type {rule}")
    require (premise == target) s!"unexpected premise of {rule}"
    let conclusion := `SJSUDecisionAudit.Result ++ stem
    let app : TheoremVal := {
      name := conclusion
      levelParams := []
      type := result.instantiate1 (mkConst completed)
      value := mkApp (mkConst rule) (mkConst completed)
    }
    let one : Table := ({} : Table).insert conclusion (.thmInfo app)
    let checked ← env.replay one
    report checked conclusion expected

/-- Allow only the old inputs and decoder as extra definitions. Every proof must replay. -/
private def additions (t : Table) (env : Kernel.Environment) : IO Table := do
  let defs := [`SJSUProof.f, `SJSUProof.b, `SJSUProof.forwardData, `SJSUProof.backwardData,
               `SJSUProof.nibble, `SJSUProof.checkpoint]
  let mut fresh : Table := {}
  for (n, ci) in t do
    if (env.find? n).isNone then
      require (!ci.isUnsafe && !ci.isPartial) s!"ineligible for replay {n}"
      match ci with
      | .thmInfo _ | .axiomInfo _ => pure ()
      | .defnInfo _ => require (defs.contains n) s!"unexpected extra definition {n}"
      | _ => throw (IO.userError s!"unexpected extra declaration {n}")
      fresh := fresh.insert n ci
  require (fresh.contains completed && defs.all fresh.contains) "expected fresh proof and inputs"
  return fresh

/-- Match Lean 4.35.0's default export, which drops metadata and clears the let hint. -/
private def exported : Expr → Expr
  | .mdata _ x => exported x
  | .letE n a v b _ => .letE n (exported a) (exported v) (exported b) false
  | .lam n a b k => .lam n (exported a) (exported b) k
  | .forallE n a b k => .forallE n (exported a) (exported b) k
  | .app f x => .app (exported f) (exported x)
  | .proj n i x => .proj n i (exported x)
  | x => x

/-- Keep the compiled local library for every name shared with the proof. -/
private def compareLocal (t : Table) (expected : NameSet) : IO Unit := do
  initSearchPath (← findSysroot)
  let src ← importModules #[{ module := `SJSUFull.Schedule.Confinement }] {}
  let localEnv := src.toKernelEnv
  for n in standard do
    let x ← lookup t n
    let some (.axiomInfo v) := localEnv.find? n | throw (IO.userError s!"not imported {n}")
    require (x.type == v.type && x.levelParams == v.levelParams) s!"standard assumption {n}"
  let fresh ← additions t localEnv
  for n in expected.toList do
    require (standard.contains n || fresh.contains n) s!"already present decision {n}"
  for n in [`SJSUSchedule.Million.test, `SJSUSchedule.Million.forwardData,
            `SJSUSchedule.Million.backwardData, checkName 0, checkName 14, checkName 16] do
    let some (.defnInfo x) := localEnv.find? n | throw (IO.userError s!"missing local {n}")
    definitionAt t n (exported x.value)
  IO.println s!"Replaying {fresh.size} additions against SJSUFull.Schedule.Confinement."
  let extended ← localEnv.replay fresh
  report extended completed expected
  attach extended expected

end SJSUDecisionAudit

open Lean SJSUDecisionAudit in
def main (args : List String) : IO Unit := do
  let path :: flags := args | throw (IO.userError "expected the schedule directory")
  require (flags == [] || flags == ["--project"]) "expected [--project]"
  let parsed ← LeanExport.parseStream (← IO.getStdin)
  let expected ← inspect parsed.constMap path
  if flags.isEmpty then
    IO.println "Compared expressions only. No kernel replay in this pass."
  else
    compareLocal parsed.constMap expected
  IO.println "Numerical decisions have not been recomputed."
