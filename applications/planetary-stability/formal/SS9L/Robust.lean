/-
Copyright (c) 2026. All rights reserved.
-/
module
public import SS9L.Route
public import SS9L.Bulk

/-!
# A second test for the same polynomial identities

The short test bounds the cleared radial residual by a derivative
estimate. If this loses too much, test the full polynomial directly.
Both branches yield the same predicate on consecutive vertices.
-/
@[expose] public section
namespace SS9L.Robust
open SS9.Wide

def test (p : Piece) (v w : Node) : Bool :=
  Bulk.test p v w || Shared.verify p v w

theorem correct (ok : NextCorrect Bulk.test) : NextCorrect test := by
  intro p v w left h
  rcases Bool.or_eq_true_iff.mp h with primary | replay
  · exact ok p v w left primary
  · refine ⟨direct p v w replay,?_⟩
    simp only [Shared.verify,Bool.and_eq_true] at replay
    exact replay.1.1.1.2

theorem accepted {i j n : Nat} {s : ByteArray} {v w : Node}
    (h : accept test i j n v w s = true) : Slice Bulk.test i j n v w := by
  have a := accept_sound h
  exact ⟨a.dates,a.anchored,fun ok ↦ a.path (correct ok)⟩

end SS9L.Robust
end
