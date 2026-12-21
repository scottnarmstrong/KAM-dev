/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
import SJSUFull.Feed.Scan
meta import SJSUFull.Feed.Scan
import SJSUFull.Ten.Examples
meta import SJSUFull.Ten.Examples

/-!
Test a block or a small part of one, optionally using outside hints.
This standalone program prints diagnostics. It produces no proof.
-/

public section
namespace SJSUSpanCLI
open SJSUTaylor SJSUReplay SJSUFeed

private def rules (p : Option Giga.Plan) : Rules :=
  match p with
  | none => ten
  | some a => long a

private def number (s : String) : IO Nat := do
  let some n := s.toNat? | throw (IO.userError "expected a natural number")
  return n

private def tick (s : String) : IO Tick := do
  let some xs := (s.trimAscii.toString.splitOn " ").mapM String.toInt? |
    throw (IO.userError "expected decimal integers separated by spaces")
  unless xs.length = 156 do throw (IO.userError "expected 156 integers in a checkpoint")
  return ⟨(xs.take 12).toArray,(xs.drop 12).toArray⟩

private def pair (rev : Bool) (k : Nat) (path : String) : IO (Tick × Tick) := do
  if path == "example" then
    let some st := Ten.Sample.pair rev k | throw (IO.userError "no example for that index")
    return st
  let [x,y] := (← IO.FS.readFile path).trimAscii.toString.splitOn "\n" |
    throw (IO.userError "expected two lines of checkpoints")
  return (← tick x,← tick y)

private def steps (p : Option Giga.Plan) : Nat → Tick → Vertex → Bool
  | 0, _, _ => true
  | n+1, x, u =>
    let f := match p with
      | none => Ten.advanceOne
      | some a => Giga.advanceOne a
    match f x u with
    | none => false
    | some (y,v) => steps p n y v

private def run (length side index path : String) (cmd : List String) : IO Unit := do
  let p ← match length with
    | "10" => pure none
    | "100" => pure (some Giga.hundred)
    | "1000" => pure (some Giga.billion)
    | _ => throw (IO.userError "expected duration 10, 100 or 1000 in millions of years")
  unless side == "forward" || side == "backward" do
    throw (IO.userError "expected forward or backward")
  let rev := side == "backward"
  let k ← number index
  unless k < ((p.map Giga.Plan.blocks).getD 4000) do
    throw (IO.userError "block index exceeds duration")
  let (s,t) ← pair rev k path
  let r := rules p
  match cmd with
  | ["sample",count] =>
    let n ← number count
    unless 1 ≤ n && n < 10000 do throw (IO.userError "sample size must be from 1 to 9999")
    let u := observe s
    unless r.vertex u && (decide (k ≠ 0) || Ten.origin rev u) && steps p n s u do
      throw (IO.userError "failed initial or local check")
    IO.println s!"Passed {side} block {k} sample ({n} intervals). No terminal comparison."
  | ["block"] =>
    let ok := match p with
      | none => Ten.block rev k s t
      | some a => Giga.block a rev k s t
    unless ok do throw (IO.userError "block failed")
    IO.println s!"Passed {side} block {k} including the terminal comparison."
  | ["hints",start,count,file] =>
    let i ← number start
    let n ← number count
    unless n > 0 && i+n ≤ 10000 do throw (IO.userError "invalid span in block")
    let b ← IO.FS.readBinFile file
    unless r.check rev (10000*k+i) n s t b do throw (IO.userError "hint check failed")
    IO.println s!"Passed {n} hinted steps at {side} block {k} offset {i}, including the join."
  | _ => throw (IO.userError "expected sample N, block or hints OFFSET N FILE")

end SJSUSpanCLI

def main (args : List String) : IO Unit := do
  match args with
  | duration :: side :: index :: data :: cmd => SJSUSpanCLI.run duration side index data cmd
  | _ => throw (IO.userError "expected MILLIONS DIRECTION BLOCK DATA COMMAND")
