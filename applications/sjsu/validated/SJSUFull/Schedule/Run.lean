/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Columns.Block
public import SJSUFull.Flex.Adaptive

/-!
One Boolean for the concurrent calculation. Each input is a pair of hex
strings, one per time direction. The supplied digits are proposals only.
A successful test enforces the full epoch condition and every local test.
-/

public section
namespace SJSUSchedule
open SJSUTaylor

/-- An arithmetic proposal procedure, independently selectable per block. -/
inductive Mode where
  | fixed
  | adaptive
  | columns

abbrev Plan := Bool → Nat → Mode

/-- The order of the three procedures used in the initial calculation. -/
@[expose] def measured : Plan := fun _ k =>
  if k < 14 then .fixed else if k < 16 then .adaptive else .columns

@[expose] def nibble (a : UInt8) : UInt8 :=
  if a < 58 then a - 48 else a - 87

/-- Each complete record has 2592 little-endian bytes written as lowercase
hexadecimal, with no separators. Decoding is total. Even truncated or
malformed inputs must pass the same dynamical tests after decoding. -/
@[expose] def checkpoint (text : String) (index : Nat) : Tick := Id.run do
  let s := text.toUTF8
  let mut out := ByteArray.emptyWithCapacity 2592
  for i in [:2592] do
    let j := 2*(index*2592+i)
    out := out.push (16 * nibble (s[j]?.getD 0) + nibble (s[j+1]?.getD 0))
  return readSeed out

@[expose] def run (m : Mode) (rev : Bool) (k : Nat) (x : Nat → Tick) : Bool :=
  match m with
  | .fixed => SJSUTaylor.checkBlock rev k x
  | .adaptive => SJSUFlex.Adaptive.checkBlock rev k x
  | .columns => SJSUColumns.checkBlock rev k x

@[expose] def single (plan : Plan) (rev : Bool) (k : Nat) (text : String) : Bool :=
  run (plan rev k) rev k (checkpoint text)

@[expose] def part (plan : Plan) (rev : Bool) (n : Nat) (text : String) : Bool :=
  (List.range n).all fun k => single plan rev k text

@[expose] def passes (plan : Plan) (n : Nat) (forward backward : String) : Bool :=
  decide (0 < n ∧ n ≤ 400) && part plan false n forward && part plan true n backward

end SJSUSchedule
