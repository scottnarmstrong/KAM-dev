/-
Copyright (c) 2026. All rights reserved.
-/
module
public import BookStream
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Local tests for a continuation without a frame change

The inverse row norm is that of a proposed inverse. The residual is
against the frame truncated to 57 bits. We account for the difference
between this matrix and the actual frame.
-/

@[expose] public section
noncomputable section
namespace SS9.Log
open Coeff Edge Set

def continuedCorner (x : Point 3) (f g : Square 3) : Corner 3 :=
  ⟨x,f,g,1/10^5⟩

theorem Band.frames {p : Band} {r : Block} {b c : ℕ} {f g : Square 3}
    (m : p.matrices b c = true) (order : r.Ordered p)
    (test : VertexRows r f g) (x : Point 3) :
    FrameTest (continuedCorner x f g) b c := by
  simp only [Band.matrices,Bool.and_eq_true,decide_eq_true_eq] at m
  obtain ⟨⟨⟨B,C⟩,E⟩,L⟩ := m
  have B' := (Nat.cast_le (α := ℚ)).mpr
    ((Nat.add_le_add_right order.limits.forward 1).trans B)
  have C' := (Nat.cast_le (α := ℚ)).mpr
    ((Nat.mul_le_mul_left 100000 order.limits.inverse).trans C)
  have E' := (Nat.cast_le (α := ℚ)).mpr
    ((Nat.mul_le_mul_right 200000 (Nat.add_le_add_right order.limits.defect 1)).trans E)
  have L' : (c:ℚ) ≤ 2000000000 := by exact_mod_cast L
  push_cast at B' C' E'
  constructor
  · norm_num [continuedCorner]
  · norm_num [continuedCorner]
  · intro i
    change magnitude f i ≤ b
    linarith only [B',test.forward i]
  · intro i
    change magnitude g i ≤ (c:ℚ) * (1-1/10^5)
    linarith only [C',test.inverse i]
  · intro i
    refine (discrepancy_bound g f i).trans ?_
    change _ ≤ 1/10^5
    linarith only [C',E',L',test.inverse i,test.residual i]

/-- One least significant unit of slack on either side covers a rounded
squared-distance polynomial. The two comparisons here use the exact square. -/
structure SquareTest (a : Band) (k : ℕ) (h : ℚ) (x : Line 3) : Prop where
  lower : (digit word a.sqLo k : ℚ)/2^48 ≤ Coeff.lower h (square x) + 1/2^48
  upper : size h (square x) ≤ ((digit word a.sqHi k : ℚ)+2)/2^48

namespace Stream

def continued (z : Stream) : Trace :=
  ⟨z.time,fun i ↦ continuedCorner (z.center i) (z.basis i) (z.proposal i),z.piece⟩

end Stream
end SS9.Log
end
end
