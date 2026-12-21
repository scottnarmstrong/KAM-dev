/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
import SJSUFull.Ten.Examples
meta import SJSUFull.Ten.Examples

/-!
Numerical demonstrations of the ten-million-year design. A sample ends
early and cannot check the final checkpoint. The full block command runs
all 10,000 intervals and checks both endpoints. These are diagnostics.
-/

public section
namespace SJSUTenExample
open SJSUTaylor SJSUReplay.Ten

private def steps : Nat → Tick → SJSUReplay.Vertex → Bool
  | 0, _, _ => true
  | i+1, x, u =>
    match advanceOne x u with
    | none => false
    | some (y,v) => steps i y v

def run (side index : String) (n : Nat) : IO Unit := do
  unless side == "forward" || side == "backward" do
    throw (IO.userError "expected forward or backward")
  let rev := side == "backward"
  let some k := index.toNat? | throw (IO.userError "expected a block number")
  let some (x,_) := Sample.pair rev k |
    throw (IO.userError "examples are forward 0, 3953, 3999 and backward 0")
  if n == 10000 then
    unless Sample.check rev k do throw (IO.userError "block failed")
    IO.println s!"Passed {side} block {k} including the terminal comparison."
  else
    let u := observe x
    unless vertex u && (decide (k ≠ 0) || origin rev u) && steps n x u do
      throw (IO.userError "sample failed")
    IO.println s!"Passed {n} sample intervals at {side} block {k}. No terminal comparison."

end SJSUTenExample

def main (args : List String) : IO Unit := do
  match args with
  | ["block",side,k] => SJSUTenExample.run side k 10000
  | ["sample",side,k,s] =>
    let some n := s.toNat? | throw (IO.userError "expected a sample size")
    unless 1 ≤ n && n < 10000 do throw (IO.userError "sample size must be from 1 to 9999")
    SJSUTenExample.run side k n
  | _ => throw (IO.userError "expected sample SIDE BLOCK STEPS or block SIDE BLOCK")
