/-
Copyright (c) 2026. All rights reserved.
-/
module
public import SS9L.PackedTape

/-!
# Connecting a bounded range of witnesses to the full trajectory
-/
@[expose] public section
namespace SS9.Wide
open Bands

theorem every_of {f : ℕ → Bool} {n : ℕ} (h : ∀ i < n, f i = true) : every f n = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [every,h _ (Nat.lt_succ_self _),ih (fun i hi ↦ h i (Nat.lt_succ_of_lt hi))]
    rfl

theorem Batch.every {f : ℕ → Bool} {n : ℕ} (h : Batch f 0 n) :
    Bands.every f n = true :=
  every_of (fun i hi ↦ h.at_index (Nat.zero_le i) hi)

theorem Passed.accept {p : Piece} {v w : Node} (h : Passed p v w) : p.accept v w = true := by
  simp only [Piece.accept,h.left.every,h.right.every,h.nominal.every,
    h.fields.every,h.columns.every,Bool.and_self]

end SS9.Wide
end
