/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SJSUFull.TenGyr.Charges
public import SJSUFull.TenGyr.IntervalProof
public import SJSUFull.TenGyr.NodeProof
public import SJSUFull.Ten.Boundary
import Mathlib.Tactic.NormNum

/-!
The proposed terminal state is compared with the state at the next
checkpoint. Only a true block boundary pays the extra tolerance.
-/

public section
noncomputable section
namespace SJSUReplay.TenGyr
open SJSUAnalysis SJSUPacked
open SJSUReplay.Giga (Plan)
open SJSUReplay.Ten (values jets)
open SJSUAnalysis.PlanarModel (l m c)

theorem center_near {a b : Vertex} (h : nearby a b = true) :
    ‖(readCorner a.read).center-(readCorner b.read).center‖ ≤ 1/2^141 := by
  apply le_trans (Ten.discrepancy (x := a.z) (y := b.z) 160 19 ?_) (by norm_num)
  intro i
  exact of_decide_eq_true (Bool.and_eq_true _ _ |>.mp (all12_true h i)).1

theorem frame_near {a b : Vertex} (h : nearby a b = true) (w : Phase) :
    ‖(readCorner a.read).frame w-(readCorner b.read).frame w‖ ≤ 12/2^67*‖w‖ := by
  change ‖SJSUPacked.combine (fun j => readPoint (byColumn a.f j) 96) w -
    SJSUPacked.combine (fun j => readPoint (byColumn b.f j) 96) w‖ ≤ _
  rw [combined_sub]
  refine le_trans (combined_bound (r := 2^29/2^96) ?_ w)
    (mul_le_mul_of_nonneg_right (by norm_num) (norm_nonneg w))
  intro j
  apply Ten.discrepancy
  intro i
  have hh := all12_true h i
  rw [Bool.and_eq_true] at hh
  exact of_decide_eq_true (all12_true hh.2 j)

variable {p : Plan} {a : Series} {n i : Nat} {rev : Bool}
theorem Ready.join (h : Ready p a rev n) (hi : i < n) :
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

end SJSUReplay.TenGyr
end
