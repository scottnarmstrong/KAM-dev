/-
Copyright (c) 2026. All rights reserved.
-/
module
public import K47.PackedRows
public import K47.PackedField
public import K47.PackedForces
import Mathlib.Tactic.NormNum

/-!
# An executable integer condition for every complete step

This condition uses the polynomial coefficients themselves. No bounds
about a solution or about real derivatives occur in the input.
-/

@[expose] public section
namespace K47.Packed
open Coeff Log Log.Binary

def Piece.accept (p : Piece) (v w : Node) : Bool :=
  every (frameRow v) 24 && every (frameRow w) 24 &&
    every (p.nominal v w) 4 && every p.interact 20 && every (p.transport v w) 96

theorem batch_of_every {f : ℕ → Bool} {n : ℕ} (h : every f n = true) : Batch f 0 n := by
  rw [← Nat.zero_add n]
  exact .rows (by simpa only [zero_add] using h)

namespace Passed
variable {p : Piece} {v w : Node}

theorem of_accept (h : p.accept v w = true) : Passed p v w := by
  simp only [Piece.accept,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩ := h
  exact ⟨batch_of_every a,batch_of_every b,batch_of_every c,batch_of_every d,batch_of_every e⟩

variable (test : Passed p v w)
include test

theorem left_ok : FrameTest v.corner directLimits.B directLimits.inv :=
  frame (fun _ hi ↦ test.left.at_index (Nat.zero_le _) hi)

theorem right_ok : FrameTest w.corner directLimits.B directLimits.inv :=
  frame (fun _ hi ↦ test.right.at_index (Nat.zero_le _) hi)

theorem position (i : ℕ) (hi : i < 4) (a : ℕ) (ha : a < 3) :
    connection p.inv (p.pos i a) v.state w.state (axis i a) = true ∧
    (p.accError i a).le large (fine*fine*denom) 1 (10^37) = true := by
  have H := test.nominal.at_index (Nat.zero_le _) hi
  exact (Bool.and_eq_true _ _).mp (every_at H a ha)

theorem variation (k : ℕ) (hk : k < 24) (i : ℕ) (hi : i < 4) (a : ℕ) (ha : a < 3) :
    (connection p.inv (p.var k i a) (fun l ↦ Join.elem v.frame l k)
        (fun l ↦ Join.elem w.frame l k) (axis i a) = true ∧
      (p.Y k i a).le small coarse 8 1 = true) ∧
    (p.varError k i a).le small (coarse*coarse*denom) 2 (10^18) = true := by
  have H := test.columns.at_index (i := 4*k+i) (Nat.zero_le _) (by omega)
  rw [Piece.transport,show (4*k+i)/4 = k by omega,show (4*k+i)%4 = i by omega] at H
  have h := every_at H a ha
  simpa only [Bool.and_eq_true] using h

theorem residual : ResidualTest p.segment p.width solarMass planetRatios directLimits := by
  refine ⟨Piece.sun_test test,Piece.pair_test test,?_,?_,?_⟩
  · intro k i a
    have H := test.variation _ (Join.address k).isLt _ i.isLt _ a.isLt
    have b := (p.y_rep (Join.address k) i a).check p.pos_width (by decide) H.1.2
    simpa only [Nat.cast_one,div_one,Nat.cast_ofNat,Piece.segment] using b
  · intro i a
    have H := test.position _ i.isLt _ a.isLt
    have b := (p.acc_rep i a).check p.pos_width (by decide) H.2
    simpa only [Nat.cast_pow,Nat.cast_one,Nat.cast_ofNat,directLimits] using b
  · intro k i a
    have H := test.variation _ (Join.address k).isLt _ i.isLt _ a.isLt
    have b := (p.var_rep k i a).check p.pos_width (by decide) H.2
    simpa only [Nat.cast_pow,Nat.cast_ofNat,directLimits] using b

theorem arc :
    ArcTest p.segment p.width solarMass planetRatios directLimits v.corner w.corner := by
  refine ⟨p.width_ok,test.residual,?_,?_⟩
  · have H := link (p := p) (f := p.pos) (v := v.state) (w := w.state) fine_pos
      (fun i hi a ha ↦ (test.position i hi a ha).1)
    rw [fine,Nat.cast_pow,Nat.cast_ofNat] at H
    exact H
  · intro k
    have H := link (p := p) (f := p.var (Join.address k))
      (v := fun l ↦ Join.elem v.frame l (Join.address k))
      (w := fun l ↦ Join.elem w.frame l (Join.address k)) coarse_pos
      (fun i hi a ha ↦ (test.variation _ (Join.address k).isLt i hi a ha).1.1)
    rw [coarse,Nat.cast_pow,Nat.cast_ofNat] at H
    exact H

end Passed
end K47.Packed
end
