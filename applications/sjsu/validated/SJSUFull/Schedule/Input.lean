/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Schedule.Run

/-!
Numerical inputs for the million-year calculation. Each literal is 401
records of 5184 hexadecimal digits. Replacing the numbers only changes
the question asked by the Boolean. Every step must still pass.
-/

public section
namespace SJSUSchedule.Million

/-- SHA-256 begins 5bbf63cc78e65721. -/
@[expose] def forwardData := include_str "forward-5bbf63cc.hex"

/-- SHA-256 begins 696d8b15da2a4416. -/
@[expose] def backwardData := include_str "backward-696d8b15.hex"

@[expose] def input (rev : Bool) : String := if rev then backwardData else forwardData

/-- The arithmetic for block k, spanning 2500 years in the indicated direction. -/
@[expose] def block (rev : Bool) (k : Nat) : Bool :=
  single measured rev k (input rev)

/-- The first n blocks on either side of the epoch. At n = 400 this includes all 800 checks.
Keep n as an argument so importing compiled code never evaluates the entire interval. -/
@[expose] def test (n : Nat) : Bool :=
  passes measured n forwardData backwardData

end SJSUSchedule.Million
