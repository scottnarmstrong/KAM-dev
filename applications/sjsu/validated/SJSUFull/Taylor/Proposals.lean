/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Taylor.Closed
public import SJSUFull.Replay.Checkpoints

/-!
Input to a parallel replay. Each start uses 12 signed 192-bit words and
144 signed 128-bit words. The integer tests apply to the decoded values.
-/

public section
namespace SJSUTaylor
open SJSUReplay

@[expose] def readSeed (bytes : ByteArray) : Tick :=
  ⟨makeVec 12 (fun i => Wire.real bytes (3*i)),
   makeVec 144 (fun i => Wire.mat bytes (36+2*i))⟩

/-- Check the indicated block independently of the rest of the run. -/
@[expose, noinline] def checkBlock (rev : Bool) (k : Nat) (f : Nat → Tick) :=
  algorithm.block rev k (f k) (f (k+1))

/-- Consecutive blocks starting at k. Every block checks both endpoints. -/
@[expose, noinline] def checkRange (rev : Bool) (k n : Nat) (f : Nat → Tick) :=
  (List.range n).all fun i => checkBlock rev (k+i) f

end SJSUTaylor
