/-
Copyright (c) 2026. All rights reserved.
-/
module
public import BookRows
public import SS9.EdgeTest
public import SS9.Trace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Relating a finite rational stream to the logged blocks

A stream specifies the proposed polynomials and integer-grid data, never
the solution of the equation. The step sizes and all times are derived
from the subdivision flags. The very first center is the dyadic SS9 epoch.
-/
@[expose] public section
noncomputable section
namespace SS9.Log
open Coeff Edge Set

/-- Zero-based index after the first nine entries, which are solar. -/
def pairIndex (i j : Fin 9) : ℕ :=
  let a := min i.val j.val
  let b := max i.val j.val
  9 + a * (17-a) / 2 + (b-a-1)

theorem pair_index : ∀ i j : Fin 9, i ≠ j → 9 ≤ pairIndex i j ∧ pairIndex i j < 45 := by
  decide +kernel

theorem neptune_pluto : pairIndex 7 8 = 44 := by decide +kernel

structure Stream where
  after : ℕ → Point 3
  basis : ℕ → Square 3
  proposal : ℕ → Square 3
  half : ℕ → Bool
  piece : ℕ → Segment

namespace Stream
variable (z : Stream)

def center : ℕ → Point 3
  | 0 => initialPoint
  | i+1 => z.after i

def cuts : ℕ → ℕ
  | 0 => 0
  | i+1 => cuts i + if z.half i then 1 else 0

def time (i : ℕ) : ℚ := (2*i - (z.cuts i:ℚ))/8

def width (i : ℕ) : ℚ := if z.half i then 1/8 else 1/4

theorem duration (i : ℕ) : z.time (i+1) - z.time i = z.width i := by
  simp only [time,width,cuts]
  split <;> push_cast <;> ring

theorem width_bounds (i : ℕ) : 1/8 ≤ z.width i ∧ z.width i ≤ 1/4 := by
  unfold width
  split <;> norm_num

/-- The state and variation join tests are the exact polynomial evaluations
at the two ends of the step, with the allowed loss on the initial speeds. -/
structure Joins (i : ℕ) : Prop where
  state : JoinTest (z.piece i).q (z.width i) (8/2^160) (z.center i) (z.center (i+1))
  columns : ∀ j, JoinTest ((z.piece i).y j) (z.width i) (8/2^96)
    (byColumn (z.basis i) j) (byColumn (z.basis (i+1)) j)

end Stream

end SS9.Log
end
end
