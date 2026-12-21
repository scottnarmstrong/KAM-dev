/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Replay.Restarted
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Payment for the actual displacement at a restart, in physical and matrix norms. -/

public section
noncomputable section
namespace SJSUReplay
open SJSUAnalysis SJSUPacked

@[expose] def fee (i : Nat) (r : ℝ) : ℝ := if (i+1)%10000 = 0 then r else 0
@[expose] def allowanceX (i : Nat) := (2*(1/2^160) : ℝ) + fee i (1/2^100)
@[expose] def allowanceF (i : Nat) := (24/2^96 : ℝ) + fee i (1/2^35)

theorem fee_nonneg (i : Nat) {r : ℝ} (h : 0 ≤ r) : 0 ≤ fee i r := by
  unfold fee
  split <;> simp [h]

theorem point_difference {x y : Point} (e : Nat) (h : ∀ i, (x i - y i).natAbs ≤ 2^56) :
    ‖readPoint x e - readPoint y e‖ ≤ 2^56/2^e := by
  apply phase_bound (by positivity)
  intro i
  rw [pick_sub,read_pick,read_pick,← sub_div,← Int.cast_sub,abs_div,abs_of_pos (by positivity :
    (0:ℝ) < 2^e)]
  exact div_le_div_of_nonneg_right
    (by simpa only [Nat.cast_pow,Nat.cast_ofNat] using int_bound (h i)) (by positivity)

theorem nearby_center {a b : Vertex} (h : nearby a b = true) :
    ‖(readCorner a.read).center-(readCorner b.read).center‖ ≤ 1/2^100 := by
  apply le_trans (point_difference (x := a.z) (y := b.z) 160 ?_) (by norm_num)
  intro i
  exact of_decide_eq_true (Bool.and_eq_true _ _ |>.mp (all12_true h i)).1

theorem nearby_frame {a b : Vertex} (h : nearby a b = true) (w : Phase) :
    ‖(readCorner a.read).frame w-(readCorner b.read).frame w‖ ≤ 1/2^35*‖w‖ := by
  change ‖SJSUPacked.combine (fun j => readPoint (byColumn a.f j) 96) w -
    SJSUPacked.combine (fun j => readPoint (byColumn b.f j) 96) w‖ ≤ _
  rw [combined_sub]
  refine le_trans (combined_bound (r := 2^56/2^96) ?_ w)
    (mul_le_mul_of_nonneg_right (by norm_num) (norm_nonneg w))
  intro j
  apply point_difference
  intro i
  have hh := all12_true h i
  rw [Bool.and_eq_true] at hh
  exact of_decide_eq_true (all12_true hh.2 j)

variable {a : Series} {rev : Bool} {i : Nat}

theorem StepAt.valid (h : StepAt a rev i) :
    ∃ b, PathTests (PlanarModel.l^2) PlanarModel.m planarTolerance b
      (SJSUPacked.path (a.jet i).data) := by
  obtain ⟨_,hh,_⟩ := h.path
  exact (interval_pass hh).valid

theorem StepAt.joins (h : StepAt a rev i) :
    Joins ((SJSUPacked.path (a.jet i).data).jet (PlanarModel.l^2) PlanarModel.m)
      (seen a.trace i) (seen a.trace (i+1)) (allowanceX i) (allowanceF i) := by
  obtain ⟨v,hv,near⟩ := h.path
  have c := (interval_pass hv).joins.joins (PlanarModel.l^2) PlanarModel.m
  by_cases endBlock : (i+1)%10000 = 0
  · rw [ite_eq_left endBlock] at near
    simp only [allowanceX,allowanceF,fee,ite_eq_left endBlock]
    refine ⟨c.start,c.initial,?_,?_,by norm_num⟩
    · exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
        (add_le_add c.center (nearby_center near))
    intro w
    rw [add_mul]
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
      (add_le_add (c.frame w) (nearby_frame near w))
  rw [ite_eq_right endBlock] at near
  subst v
  simp only [allowanceX,allowanceF,fee,ite_eq_right endBlock,add_zero]
  exact c

end SJSUReplay
end
