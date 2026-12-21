/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
import SJSUFull.Schedule.Input
meta import SJSUFull.Schedule.Input

/-!
Run from the application directory. The inputs command checks the two
strings against the files. A sample checks a few of the local intervals.
A block includes all 10000 intervals and its terminal comparison. The
printed result of this command is a diagnostic only.
-/

public section
namespace SJSUBlock
open SJSUSchedule SJSUSchedule.Million

private def compare (name expected : String) : IO Unit := do
  let text ← IO.FS.readFile ("SJSUFull/Schedule/" ++ name)
  unless text.utf8ByteSize == 401*5184 && text == expected do
    throw (IO.userError ("checkpoint file differs from the module or has wrong size, " ++ name))
  unless text.all fun c => c.isDigit || ('a' ≤ c && c ≤ 'f') do
    throw (IO.userError ("expected lowercase hexadecimal in " ++ name))

def checkInputs : IO Unit := do
  compare "forward-5bbf63cc.hex" forwardData
  compare "backward-696d8b15.hex" backwardData
  IO.println "Both tables agree with the compiled inputs, 401 records each."

private def sample (rev : Bool) (k n : Nat) : Bool :=
  let x := checkpoint (input rev) k
  match measured rev k with
  | .fixed => SJSUTaylor.algorithm.part rev (10000*k) n x (fun _ => true)
  | .adaptive => SJSUFlex.Adaptive.method.part rev (10000*k) n x (fun _ => true)
  | .columns => SJSUColumns.part rev (10000*k) n x (fun _ => true)

def run (side index : String) (n : Nat) : IO Unit := do
  unless side == "forward" || side == "backward" do
    throw (IO.userError "expected forward or backward")
  let some k := index.toNat? | throw (IO.userError "expected a block number")
  unless k < 400 do throw (IO.userError "block number must be from 0 to 399")
  let rev := side == "backward"
  checkInputs
  if n == 10000 then
    unless block rev k do throw (IO.userError "block failed")
    IO.println s!"Passed {side} block {k} including the terminal comparison."
  else
    unless sample rev k n do throw (IO.userError "sample failed")
    IO.println s!"Passed {n} sample intervals at {side} block {k}. No terminal comparison."

end SJSUBlock

def main (args : List String) : IO Unit := do
  match args with
  | ["inputs"] => SJSUBlock.checkInputs
  | ["block",side,k] => SJSUBlock.run side k 10000
  | ["sample",side,k,s] =>
    let some n := s.toNat? | throw (IO.userError "expected a sample size")
    unless 1 ≤ n && n < 10000 do throw (IO.userError "sample size must be from 1 to 9999")
    SJSUBlock.run side k n
  | _ => throw (IO.userError "expected inputs, sample SIDE BLOCK STEPS or block SIDE BLOCK")
