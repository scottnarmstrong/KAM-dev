/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Replay.Read
import Mathlib.Tactic.FinCases

/-! Soundness of the node tests. -/

public section
namespace SJSUReplay
open SJSUAnalysis.PlanarRecords

theorem sum_eq {A : Type} [AddCommMonoid A] (f : Slot → A) :
    sum12 f = ∑ i, f i := by
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three, sum12,sum2,sum3]

theorem norm_eq (M : Matrix) (i : Slot) : norm (M i) = SJSUPacked.magnitude M i := by
  exact sum_eq _

theorem residual_eq (v : Vertex) (i : Slot) :
    residual v i = SJSUPacked.diffI v.inv v.f i := by
  funext j
  unfold residual
  rw [sum_eq]
  rfl

theorem invertible_pass {v : Vertex} (h : invertible v = true) :
    SJSUPacked.InverseRows v.f v.inv v.b v.p := by
  have hh := all12_true h
  simp only [decide_eq_true_eq,residual_eq,norm_eq] at hh
  exact ⟨fun i => (hh i).1,fun i => (hh i).2.1,fun i => (hh i).2.2⟩

theorem small_pass {x y : Int} (h : small x y = true) : SJSUPacked.tinyI x y := by
  rw [small,decide_eq_true_eq,Int.natCast_natAbs] at h
  exact h

theorem observed_pass {z : Point} {i : Body} {y : Reading} (h : observation z i y = true) :
    SJSUPacked.Observed (readings i) z i y.read := by
  simp only [observation,Bool.and_eq_true,decide_eq_true_eq,inGrid] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hR,hV⟩,hw⟩,ha⟩,he⟩,hr⟩,hg⟩,hc⟩,h1⟩,h2⟩ := h
  refine ⟨hR,hV,hw,ha,he,small_pass hr,small_pass hg,small_pass hc,?_,?_⟩
  · fin_cases i <;> exact h1
  · fin_cases i <;> exact h2

structure Vertex.Good (v : Vertex) : Prop where
  frame : v.b ≤ 6*2^96
  inverse : v.p ≤ 11000000*2^32
  check : SJSUPacked.InverseRows v.f v.inv v.b v.p
  obs : ∀ i, SJSUPacked.Observed (readings i) v.z i (v.obs i).read

theorem vertex_pass {v : Vertex} (h : vertex v = true) : v.Good := by
  simp only [vertex,Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨h.1.1.1,h.1.1.2,invertible_pass h.1.2,fun i => observed_pass (all3_true h.2 i)⟩

end SJSUReplay
