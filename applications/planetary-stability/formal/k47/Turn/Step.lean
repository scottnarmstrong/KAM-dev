/-
Copyright (c) 2026. All rights reserved.
-/
module
public import Turn.Projection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Prograde motion on a whole step from two endpoint tests
-/
@[expose] public section
noncomputable section
namespace K47N.Turn
open Set

variable {i : Fin 4} {x : ℝ → Point4} {a b T : ℝ} {p q : Point4}

structure Step (i : Fin 4) (x : ℝ → Point4) (T a b : ℝ) (p q : Point4) : Prop where
  smooth : Smooth i x T
  inside : Icc a b ⊆ Icc 0 T
  ordered : a < b
  width : b-a ≤ 0.25
  left : Valid i p
  right : Valid i q
  start : Accurate (x a) p
  stop : Accurate (x b) q

theorem tol_eq (i : Fin 4) : tol i = cap i / 8 + 0.001 := by
  by_cases h : i = 0
  · subst i; norm_num [tol,velTol,cap]
  · have g : i.val ≠ 0 := fun p ↦ h (Fin.ext p)
    norm_num [tol,velTol,cap,h,g]

theorem gate_le (i : Fin 4) : cap i / 4 + 0.001 ≤ gate i := by
  by_cases h : i = 0
  · subst i; norm_num [gate,gateTol,cap]
  · have g : i.val ≠ 0 := fun p ↦ h (Fin.ext p)
    norm_num [gate,gateTol,cap,h,g]

private theorem combine {x y z a b : ℝ} (p : |x - y| ≤ a) (q : |y - z| ≤ b) :
    |x - z| ≤ a + b := by
  rw [← sub_add_sub_cancel x y z]
  exact (abs_add_le _ _).trans (add_le_add p q)

theorem prograde (r : Valid i p) (hu : |q.u| ≤ 0.58) (hv : |q.v| ≤ 0.58)
    (dx : |q.x - p.x| ≤ 0.073) (dy : |q.y - p.y| ≤ 0.073)
    (du : |q.u - p.u| ≤ tol i) (dv : |q.v - p.v| ≤ tol i) : 0 < det q := by
  have xx : |(q.x-p.x)*q.v| ≤ 0.073*0.58 := by
    rw [abs_mul]
    exact mul_le_mul dx hv (abs_nonneg _) (by norm_num)
  have yy : |(q.y-p.y)*q.u| ≤ 0.073*0.58 := by
    rw [abs_mul]
    exact mul_le_mul dy hu (abs_nonneg _) (by norm_num)
  have uu : |(q.u-p.u)*p.y| ≤ tol i*|p.y| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right du (abs_nonneg _)
  have vv : |(q.v-p.v)*p.x| ≤ tol i*|p.x| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right dv (abs_nonneg _)
  have idn : det q = det p + (q.x-p.x)*q.v - (q.y-p.y)*q.u +
      (q.v-p.v)*p.x - (q.u-p.u)*p.y := by unfold det;ring
  linarith only [idn,r.angular,(abs_le.mp xx).1,(abs_le.mp yy).2,
    (abs_le.mp vv).1,(abs_le.mp uu).2]

namespace Step
variable (h : Step i x T a b p q)
include h

theorem first : a ∈ Icc a b := left_mem_Icc.mpr h.ordered.le
theorem last : b ∈ Icc a b := right_mem_Icc.mpr h.ordered.le

theorem speed {t : ℝ} (ht : t ∈ Icc a b) : |(x t).u| ≤ 0.58 ∧ |(x t).v| ≤ 0.58 := by
  have dif := abs_of_nonneg (sub_nonneg.mpr ht.1)
  have len : |t-a| ≤ 0.25 := by rw [dif]; linarith only [h.width,ht.2]
  have z := mul_le_mul (cap_bounds i).2 len (abs_nonneg _) (by norm_num)
  have u := combine ((h.smooth.du t (h.inside ht) a (h.inside h.first)).trans z) h.start.u
  have v := combine ((h.smooth.dv t (h.inside ht) a (h.inside h.first)).trans z) h.start.v
  constructor
  · linarith only [(abs_sub_abs_le_abs_sub _ _).trans u,h.left.sx]
  · linarith only [(abs_sub_abs_le_abs_sub _ _).trans v,h.left.sy]

theorem position {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    |(x t).x-(x s).x| ≤ 0.58*|t-s| ∧ |(x t).y-(x s).y| ≤ 0.58*|t-s| := by
  constructor
  · exact change_bound (convex_Icc a b) (fun u hu ↦ (h.smooth.dx u (h.inside hu)).mono h.inside)
      (fun _ hu ↦ (h.speed hu).1) t ht s hs
  · exact change_bound (convex_Icc a b) (fun u hu ↦ (h.smooth.dy u (h.inside hu)).mono h.inside)
      (fun _ hu ↦ (h.speed hu).2) t ht s hs

theorem from_left {t : ℝ} (ht : t ∈ Icc a b) :
    |(x t).x-p.x| ≤ 0.15 ∧ |(x t).y-p.y| ≤ 0.15 := by
  obtain ⟨lx,ly⟩ := h.position h.first ht
  have c := combine lx h.start.x
  have d := combine ly h.start.y
  rw [abs_of_nonneg (sub_nonneg.mpr ht.1)] at c d
  constructor <;> linarith only [c,d,h.width,ht.2]

theorem ascending (hi : gate i < p.v) {t : ℝ} (ht : t ∈ Icc a b) : 0 < (x t).v := by
  have len : |t-a| ≤ 1/4 := by
    rw [abs_of_nonneg (sub_nonneg.mpr ht.1)]; linarith only [ht.2,h.width]
  have u := h.smooth.dv t (h.inside ht) a (h.inside h.first)
  have v := combine (u.trans (mul_le_mul_of_nonneg_left len (cap_bounds i).1)) h.start.v
  linarith only [hi,gate_le i,(abs_le.mp v).1]

theorem near_end {s t : ℝ} {r : Point4} (hr : Valid i r)
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (close : Accurate (x s) r)
    (half : |t-s| ≤ 1/8) : 0 < det (x t) := by
  have d := mul_le_mul_of_nonneg_left half (cap_bounds i).1
  have u := combine ((h.smooth.du t (h.inside ht) s (h.inside hs)).trans d) close.u
  have v := combine ((h.smooth.dv t (h.inside ht) s (h.inside hs)).trans d) close.v
  obtain ⟨lx,ly⟩ := h.position hs ht
  apply prograde hr (h.speed ht).1 (h.speed ht).2
  · linarith only [combine lx close.x,half]
  · linarith only [combine ly close.y,half]
  · linarith only [u,tol_eq i]
  · linarith only [v,tol_eq i]

theorem positive {t : ℝ} (ht : t ∈ Icc a b) : 0 < det (x t) := by
  by_cases small : t-a ≤ 1/8
  · exact h.near_end h.left h.first ht h.start (by rwa [abs_of_nonneg (sub_nonneg.mpr ht.1)])
  · apply h.near_end h.right h.last ht h.stop
    rw [abs_of_nonpos (sub_nonpos.mpr ht.2)]
    linarith only [small,h.width]

end Step
end K47N.Turn
end
end
