/-
Copyright (c) 2026. All rights reserved.
-/
module
public import SS9L.PackedWitness

/-!
# Direct arithmetic for native evaluation

This function is definitionally the same test as Piece.accept.
The inputs to the test can come from an external producer.
-/
@[expose] public section
namespace SS9L
open SS9.Wide SS9.Bands

@[noinline] def full (p : Piece) (v w : Node) : Bool :=
  every (frameRow v) 54 && every (frameRow w) 54 &&
    every (p.nominal v w) 9 && every p.interact 90 && every (p.transport v w) 486

theorem batch {f : Nat → Bool} {n : Nat} (h : every f n = true) : Batch f 0 n := by
  rw [← Nat.zero_add n]
  exact .rows (by simpa only [Nat.zero_add] using h)

theorem sound {p : Piece} {v w : Node} (h : full p v w = true) : Passed p v w := by
  simp only [full,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩ := h
  exact ⟨batch a,batch b,batch c,batch d,batch e⟩

end SS9L
end
