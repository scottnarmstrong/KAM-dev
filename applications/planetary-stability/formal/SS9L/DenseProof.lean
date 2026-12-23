/-
Copyright (c) 2026. All rights reserved.
-/
module
public import SS9L.Dense
public import SS9L.SpreadProof
public import SS9L.BitsProof

/-!
# Recovering the complete variational equation from the moment tests
-/

public section
namespace SS9L.Dense
open SS9 SS9.Bands SS9.Wide
open SS9L.Shared (Matrix grid_eq table_eq assembled_eq)
set_option exponentiation.threshold 2048

theorem data_eq (p : Piece) (k i a : ℕ) :
    Spread.Matches p.inv (columnData p k i a) (p.var k i a) := Spread.read_eq ..

theorem columns_sound (p : Piece) (v w : Node) (h : columns p v w = true) :
    Coupled.columns p v w = true := by
  simp only [columns,Bits.tidal_eq,Shared.tidal,table_eq,grid_eq,column,Coupled.actions_eq,
    assembled_eq,Mask.variation_eq,Mask.linear_eq] at h
  simp only [Coupled.columns,Shared.tidal,table_eq,grid_eq,Coupled.column,Coupled.actions_eq,
    assembled_eq]
  refine Symmetric.realize fun n hn ↦ Symmetric.realize fun a ha ↦ ?_
  have step := every_at (every_at h n hn) a ha
  have H := data_eq p (n/9) (n%9) a
  rw [H.connection] at step
  obtain ⟨clock,acc⟩ := Bool.and_eq_true_iff.mp step
  obtain ⟨link,ok⟩ := Bool.and_eq_true_iff.mp clock
  refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨link,H.word.le ok⟩,Covers.le ?_ acc⟩
  apply Covers.minus _ (H.accel.scale _)
  apply Covers.assemble
  intro i j
  apply Covers.sum
  intro u
  exact (Covers.refl (p.J i j a u)).times
    (Covers.dx (fun r t ↦ (data_eq p (n/9) r t).word) i j u)

theorem correct : NextCorrect test := by
  intro p v w left h
  simp only [test,Bits.positions_eq,Bits.fields_eq,Bool.and_eq_true] at h
  exact Coupled.correct p v w left (Bool.and_eq_true_iff.mpr ⟨by
    simp only [Bool.and_eq_true]
    exact h.1,columns_sound p v w h.2⟩)

end SS9L.Dense
end
