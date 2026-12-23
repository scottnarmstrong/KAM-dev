/-
Copyright (c) 2026. All rights reserved.
-/
module
public import SS9L.DigitsProof
public import SS9L.Speed
public import SS9L.Path

/-!
# The parallel coefficient sums implement the original integer test
-/

public section
namespace SS9L.Speed
open SS9 SS9.Bands SS9.Wide

private theorem big : 2^(2*832-1:Nat) = (large:Nat) := by
  unfold large
  rw [show 2*832-1 = (1663:Nat) by decide]
private theorem little : 2^(2*160-1:Nat) = (small:Nat) := by
  unfold small
  rw [show 2*160-1 = (319:Nat) by decide]

theorem positions_eq (p : Piece) (v w : Node) :
    positions p v w = Shared.positions p v w := by
  simp only [positions,Shared.positions,Digits.le_eq (by decide : 0 < 832),big]

theorem distances_eq (k j : Nat) (s w : Word) :
    distances k j s w = Shared.distances k j s w := by
  simp only [distances,Shared.distances,Digits.size_eq (by decide : 0 < 832),
    Digits.lower_eq (by decide : 0 < 832),big]

theorem edgeTest_eq (x : Nat → Word) (w : Word) (tide : Shared.Matrix (List Int)) (i j : Nat) :
    edgeTest x w tide i j = Shared.edgeTest x w tide i j := by
  simp only [edgeTest,Shared.edgeTest,distances_eq,Piece.allowance,
    Digits.lower_eq (by decide : 0 < 832),Digits.le_eq (by decide : 0 < 832),big]

theorem fields_eq (p : Piece) : fields p = Shared.fields p := by
  simp only [fields,Shared.fields,edgeTest_eq]

theorem column_eq (p : Piece) (v w : Shared.Matrix Int) (J : Shared.Tide) (k : Nat) :
    column p v w J k = Shared.column p v w J k := by
  simp only [column,Shared.column,Digits.le_eq (by decide : 0 < 160),little]

theorem columns_eq (p : Piece) (v w : Node) : columns p v w = Shared.columns p v w := by
  rw [columns,Shared.columns,show column p = Shared.column p from
    funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ column_eq ..]

theorem verify_eq (p : Piece) (v w : Node) : verify p v w = full p v w := by
  rw [← Shared.verify_eq,verify,Shared.verify,positions_eq,fields_eq,columns_eq]

theorem correct : Correct verify := by
  intro p v w h
  rw [verify_eq] at h
  exact sound h

end SS9L.Speed
end
