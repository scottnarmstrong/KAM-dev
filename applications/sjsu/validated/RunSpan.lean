/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
import SJSUFull.TenGyr.Rules
meta import SJSUFull.TenGyr.Rules
import SJSUFull.Ten.Examples
meta import SJSUFull.Ten.Examples

/-!
Test a block or a small part of one, optionally using outside hints.
This standalone program prints diagnostics. It produces no proof.
-/

public section
namespace SJSUSpanCLI
open SJSUTaylor SJSUReplay SJSUFeed

private structure Example where
  blocks : Nat
  rule : Rules
  trial : Tick → Bool → Jet × Tick

private def profile (length : String) : IO Example := do
  match length with
  | "10" => return ⟨4000,ten,Ten.trial⟩
  | "100" => return ⟨Giga.hundred.blocks,long Giga.hundred,Giga.trial⟩
  | "1000" => return ⟨Giga.billion.blocks,long Giga.billion,Giga.trial⟩
  | "10000" => return ⟨TenGyr.design.blocks,tenGyr,Giga.trial⟩
  | _ => throw (IO.userError "expected 10, 100, 1000 or 10000 million years")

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

private def candidate (p : Example) (x : Tick) (u : Vertex) (retry : Bool) :=
  let (d,y) := p.trial x retry
  (p.rule.accept u ⟨d,y,0⟩).map fun v => (y,v)

private def steps (p : Example) (endPoint : Option Vertex) : Nat → Tick → Vertex → Bool
  | 0, _, u => endPoint.all fun v => p.rule.nearby u v
  | n+1, x, u =>
    match candidate p x u false <|> candidate p x u true with
    | none => false
    | some (y,v) => steps p endPoint n y v

private def run (length side index path : String) (cmd : List String) : IO Unit := do
  let p ← profile length
  unless side == "forward" || side == "backward" do
    throw (IO.userError "expected forward or backward")
  let rev := side == "backward"
  let k ← number index
  unless k < p.blocks do
    throw (IO.userError "block index exceeds duration")
  let (s,t) ← pair rev k path
  let r := p.rule
  match cmd with
  | ["sample",count] =>
    let n ← number count
    unless 1 ≤ n && n < 10000 do throw (IO.userError "sample size must be from 1 to 9999")
    let u := observe s
    unless r.vertex u && (decide (k ≠ 0) || Ten.origin rev u) && steps p none n s u do
      throw (IO.userError "failed initial or local check")
    IO.println s!"Passed {side} block {k} sample ({n} intervals). No terminal comparison."
  | ["block"] =>
    let u := observe s
    let v := observe t
    let ok := r.vertex u && r.vertex v && (decide (k ≠ 0) || Ten.origin rev u) &&
      steps p (some v) 10000 s u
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
