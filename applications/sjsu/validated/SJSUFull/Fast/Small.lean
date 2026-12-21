/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Fast.Linear
public import SJSUFull.Replay.NodeProof
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
The preliminary row tests bound every entry of the matrix product.
Even the sum of all absolute residuals in one row fits in a lane.
-/

public section
namespace SJSUFast
open SJSUReplay SJSUReplay.Radix

theorem le_row (x : Point) (j : Slot) : (x j).natAbs ≤ SJSUReplay.norm x := by
  rw [SJSUReplay.norm,sum_eq]
  exact Finset.single_le_sum (f := fun i => (x i).natAbs)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)

theorem row_le (x : Point) {m : Nat} (h : ∀ j, (x j).natAbs ≤ m) :
    SJSUReplay.norm x ≤ 12*m := by
  rw [SJSUReplay.norm,sum_eq]
  calc
    _ ≤ ∑ _ : Slot, m := Finset.sum_le_sum (fun j _ => h j)
    _ = _ := by simp [Slot,Axis,Body]

theorem sum_le_row (x : Point) : (sum12 x).natAbs ≤ SJSUReplay.norm x := by
  rw [SJSUReplay.norm,sum_eq,sum_eq]
  apply Int.ofNat_le.mp
  simp only [Int.natCast_natAbs,Nat.cast_sum]
  exact Finset.abs_sum_le_sum_abs _ _

theorem smallRow (x : Vertex) (b : x.b ≤ 6*2^96) (p : x.p ≤ 11000000*2^32)
    (hf : ∀ i, SJSUReplay.norm (x.f i) ≤ x.b)
    (hi : ∀ i, SJSUReplay.norm (x.inv i) ≤ x.p) (i : Slot) :
    SJSUReplay.norm (SJSUReplay.residual x i) < half 191 := by
  let m := (11000000*2^32)*(6*2^96)
  suffices SJSUReplay.norm (SJSUReplay.residual x i) ≤ 12*(2^128+12*m) by
    exact this.trans_lt (by decide)
  apply row_le
  intro j
  unfold SJSUReplay.residual
  apply (Int.natAbs_sub_le _ _).trans
  apply Nat.add_le_add
  · split <;> decide
  apply (sum_le_row _).trans
  apply row_le
  intro k
  rw [Int.natAbs_mul]
  exact Nat.mul_le_mul ((le_row _ k).trans ((hi i).trans p))
    ((le_row _ j).trans ((hf k).trans b))

theorem score_eq (x : Vertex) (i : Slot)
    (h : SJSUReplay.norm (SJSUReplay.residual x i) < half 191) :
    scoreRow (x.inv i) x.f i = SJSUReplay.norm (SJSUReplay.residual x i) := by
  rw [scoreRow,← packResidual,rowScore _ h]

end SJSUFast
