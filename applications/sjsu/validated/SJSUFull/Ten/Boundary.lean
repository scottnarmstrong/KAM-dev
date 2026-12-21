/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SJSUFull.Ten.Charges
public import SJSUFull.Ten.IntervalProof
public import SJSUFull.Ten.NodeProof
import Mathlib.Tactic.NormNum

/-!
The proposed terminal state is compared with the state at the next
checkpoint. Only a true block boundary pays the extra tolerance.
-/

public section
noncomputable section
namespace SJSUReplay.Ten
open SJSUAnalysis SJSUPacked
open SJSUAnalysis.PlanarModel (l m c)

theorem discrepancy {x y : Point} (e b : Nat) (h : ∀ i, (x i - y i).natAbs ≤ 2^b) :
    ‖readPoint x e - readPoint y e‖ ≤ 2^b/2^e := by
  apply phase_bound (by positivity)
  intro i
  rw [pick_sub,read_pick,read_pick,← sub_div,← Int.cast_sub,abs_div,abs_of_pos (by positivity :
    (0:ℝ) < 2^e)]
  exact div_le_div_of_nonneg_right
    (by simpa only [Nat.cast_pow,Nat.cast_ofNat] using int_bound (h i)) (by positivity)

theorem center_near {a b : Vertex} (h : nearby a b = true) :
    ‖(readCorner a.read).center-(readCorner b.read).center‖ ≤ 1/2^110 := by
  apply le_trans (discrepancy (x := a.z) (y := b.z) 160 50 ?_) (by norm_num)
  intro i
  exact of_decide_eq_true (Bool.and_eq_true _ _ |>.mp (all12_true h i)).1

theorem frame_near {a b : Vertex} (h : nearby a b = true) (w : Phase) :
    ‖(readCorner a.read).frame w-(readCorner b.read).frame w‖ ≤ 12/2^56*‖w‖ := by
  change ‖SJSUPacked.combine (fun j => readPoint (byColumn a.f j) 96) w -
    SJSUPacked.combine (fun j => readPoint (byColumn b.f j) 96) w‖ ≤ _
  rw [combined_sub]
  refine le_trans (combined_bound (r := 2^40/2^96) ?_ w)
    (mul_le_mul_of_nonneg_right (by norm_num) (norm_nonneg w))
  intro j
  apply discrepancy
  intro i
  have hh := all12_true h i
  rw [Bool.and_eq_true] at hh
  exact of_decide_eq_true (all12_true hh.2 j)

variable {a : Series} {n i : Nat} {rev : Bool}
@[expose] def jets (a : Series) (i : Nat) :=
  (SJSUPacked.path (a.jet i).data).jet (l^2) c

theorem Ready.join (h : Ready a rev n) (hi : i < n) :
    Joins (jets a i) (values a i) (values a (i+1)) (U i) (V i) := by
  obtain ⟨v,hv,near⟩ := h.path i hi
  have link := (interval_pass hv).1.joins (l^2) c
  have step : v = a.node (i+1) ∨ (i+1)%10000 = 0 ∧ nearby v (a.node (i+1)) = true := near
  by_cases edge : (i+1)%10000 = 0
  · have near' : nearby v (a.node (i+1)) = true := by
      rcases step with rfl | ⟨_,hk⟩
      · simp [nearby,all12,all3,all2]
      exact hk
    simp only [U,V,fee,ite_eq_left edge]
    refine ⟨link.start,link.initial,?_,?_,by norm_num⟩
    · exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
        (add_le_add link.center (center_near near'))
    intro w
    rw [add_mul]
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
      (add_le_add (link.frame w) (frame_near near' w))
  obtain rfl := step.resolve_right (fun k => edge k.1)
  simp only [U,V,fee,ite_eq_right edge,add_zero]
  exact link

end SJSUReplay.Ten
end
