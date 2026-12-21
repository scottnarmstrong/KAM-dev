/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Quadratic.Capture
import Mathlib.Tactic.NormNum

/-!
Project the initial displacement in each of the two linear frames.
Taking the maximum after the matrix multiplication retains the signs
that are lost when first enclosing the displacement in a Cartesian cube.
-/

public section
noncomputable section
namespace SJSUQuadratic.Finite
open SJSUAnalysis SJSURational SJSURational.Planar
open SJSUAnalysis.PlanarModel SJSUAnalysis.PlanarBridge

theorem Captured.start {d : Ledger} {p : Point 2} {y : Array ℤ} {a : Records}
    (h : Captured d p y a) (ok : Checked d) {x : Phase}
    (inv : matrixMul (Seed.frame y) (Seed.inverse y) = eye 2)
    (test : ‖readMap (Seed.inverse y) (x-readPoint p)‖ ≤ (Seed.radius:ℝ)) :
    (d.witness a).trace.Starts x (d.s:ℝ) := by
  have t := h.included.start ok.table
  refine ⟨Rat.cast_nonneg.mpr t.radius,?_,?_,?_⟩
  · refine ⟨readMap (Seed.inverse y) (x-readPoint p),
      test.trans (Rat.cast_le.mpr ok.supports),?_⟩
    change x-readPoint (a.node 0).point.z =
      readMap (a.node 0).point.F (readMap (Seed.inverse y) (x-readPoint p))
    rw [h.initial,h.basis,Rectangle.identity inv]
  · have hh := (Rat.cast_lt (K := ℝ)).mpr t.factor
    rw [Scalar.cast_rate,Rat.cast_one] at hh
    exact hh
  have hh := (Rat.cast_le (K := ℝ)).mpr t.bound
  push_cast at hh
  exact hh

@[expose] def Inside (x : Phase) :=
  ‖readMap (Seed.inverse Seed.forward) (x-readPoint epoch)‖ ≤ (Seed.radius:ℝ) ∧
  ‖readMap (Seed.inverse Seed.backward)
    (SJSUAnalysis.flip x-readPoint (reversePoint epoch))‖ ≤ (Seed.radius:ℝ)

theorem Both.inside {d e : Ledger} (h : Both d e) (hd : Checked d) (he : Checked e)
    {z : Canonical.Phase 2} (hx : Inside (Canonical.input l μ ν z)) : FullMillion z := by
  obtain ⟨a,b,ha,hb⟩ := h
  exact SJSUQuadratic.Planar.projected (ha.included.start hd.table).tests.sound
    (hb.included.start he.table).tests.sound (ha.start hd Seed.first.inverse_eq hx.1)
    (hb.start he Seed.second.inverse_eq hx.2)

namespace Seed

@[expose] def reverseRows (G : Square 2) : Square 2 :=
  fun i j ↦ if i.1 = 0 then G i j else -G i j

theorem reverse_map (G : Square 2) (t : Phase) :
    readMap (reverseRows G) t = SJSUAnalysis.flip (readMap G t) := by
  apply sub_eq_zero.mp
  apply norm_le_zero_iff.mp
  apply phase_bound le_rfl
  intro i
  rw [pick_sub,abs_nonpos_iff,sub_eq_zero,read_row]
  by_cases h : i.1 = 0
  · rw [show pick (SJSUAnalysis.flip (readMap G t)) i = pick (readMap G t) i by
      simp only [pick,h,SJSUAnalysis.flip,ite_true]]
    simp only [reverseRows,h,ite_true,read_row]
  rw [show pick (SJSUAnalysis.flip (readMap G t)) i = -pick (readMap G t) i by
    simp only [pick,ite_eq_right h,SJSUAnalysis.flip,Pi.neg_apply]]
  simp only [reverseRows,ite_eq_right h,Rat.cast_neg,mul_neg,Finset.sum_neg_distrib,read_row]

@[expose] def Fits (P G : Square 2) :=
  ∀ i, magnitude (matrixMul P G) i + magnitude P i*(1/2^160) ≤ radius

theorem Fits.project {P G : Square 2} (h : Fits P G) (t x : Phase) (ht : ‖t‖ ≤ 1)
    (hx : ‖x‖ ≤ 1/2^160) : ‖readMap P (readMap G t+x)‖ ≤ (radius:ℝ) := by
  apply phase_bound (by unfold radius; positivity)
  intro i
  have hn (A : Square 2) : 0 ≤ (magnitude A i:ℝ) := by
    apply Rat.cast_nonneg.mpr
    exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  rw [map_add,pick_add,← read_product]
  have h1 := (row_bound (matrixMul P G) t i).trans (mul_le_mul_of_nonneg_left ht (hn _))
  have h2 := (row_bound P x i).trans (mul_le_mul_of_nonneg_left hx (hn _))
  rw [mul_one] at h1
  have h3 := (Rat.cast_le (K := ℝ)).mpr (h i)
  push_cast at h3
  exact (abs_add_le _ _).trans ((add_le_add h1 h2).trans h3)

end Seed
end SJSUQuadratic.Finite
end
