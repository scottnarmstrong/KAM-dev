/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Shift.Paths
public import SJSUFull.Replay.Boundary
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Count the expensive joins even for a start between two recorded blocks.
In reverse order, it is the discrepancy at the destination of the
reversed step that matters for the next projection.
-/

public section
noncomputable section
namespace SJSUShift.Sparse
open SJSUAnalysis SJSUReplay

@[expose] def index (rev : Bool) (k i : ℕ) :=
  if rev then k-(i+1)-1 else k+i

@[expose] def number (rev : Bool) (k i : ℕ) :=
  if rev then (k-1)/10000 - (k-1-i)/10000 else (k+i)/10000 - k/10000

@[expose] def sum (rev : Bool) (k : ℕ) (u a p : ℝ) (i : ℕ) :=
  u + i*a + number rev k i * p

theorem few (rev : Bool) (k i : ℕ) : number rev k i ≤ i/10000+1 := by
  cases rev <;> simp only [number,ite_true,Bool.false_eq_true,ite_false] <;> omega

theorem step (rev : Bool) (k i : ℕ) :
    number rev k (i+1) = number rev k i + if (index rev k i + 1)%10000 = 0 then 1 else 0 := by
  cases rev <;> simp only [number,index,ite_true,Bool.false_eq_true,ite_false] <;> split <;> omega

theorem first (rev : Bool) (k : ℕ) (u a p : ℝ) : sum rev k u a p 0 = u := by
  cases rev <;> simp [sum,number]

theorem next (rev : Bool) (k i : ℕ) (u a p : ℝ) :
    sum rev k u a p (i+1) = sum rev k u a p i + (a + fee (index rev k i) p) := by
  unfold sum fee
  rw [step]
  split <;> push_cast <;> ring

/-- Uniform upper bounds suitable for the 12- and 18-dimensional inputs.
Only the planar computation uses the extra allowance every 10,000 steps. -/
@[expose] def state (i : ℕ) := allowanceX i
@[expose] def matrix (i : ℕ) := (36/2^96:ℝ) + fee i (1/2^35)

theorem jumps : Jumps 12000000 state matrix := by
  constructor <;> intro i <;> by_cases h : (i+1)%10000 = 0 <;>
    norm_num [state,matrix,allowanceX,fee,h]

end SJSUShift.Sparse
end
