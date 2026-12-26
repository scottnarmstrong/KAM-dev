/-
Copyright (c) 2026. All rights reserved.
-/
module
public import SS9.Join150

/-!
# Small integer tests at the initial epoch

All matrices use the existing 96-bit grid. The diagonal weights on the
physical data can vary with the body and with the Cartesian component.
-/
@[expose] public section
namespace SS9Wide
open SS9.Join

def defect (P F : Rows) (i : Nat) : Int :=
  sumTo (fun j ↦ (product P F i j - (if i = j then (unit : Int)^2 else 0)).natAbs) 54

def inverseTest (P : Rows) (i : Nat) : Bool :=
  decide (10^20 * defect P Later.first i ≤ (unit : Int)^2)

def weighted (P : Rows) (w : Nat → Nat) (i : Nat) : Int :=
  sumTo (fun j ↦ (elem P i j).natAbs * (w j : Int)) 54

def weightedTest (P : Rows) (w : Nat → Nat) (r : Nat) (i : Nat) : Bool :=
  decide (weighted P w i ≤ (r:Int) * unit)

def uniform (j : Nat) : Nat := if j < 27 then 32 else 1

def rangeTest (test : Nat → Bool) (start : Nat) : Nat → Bool
  | 0 => true
  | n+1 => test (start+n) && rangeTest test start n

inductive Verified (test : Nat → Bool) : Nat → Nat → Prop
  | rows {i n} (h : rangeTest test i n = true) : Verified test i (i+n)
  | join {i j k} (a : Verified test i j) (b : Verified test j k) : Verified test i k

end SS9Wide
end
