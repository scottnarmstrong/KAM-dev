/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Polynomial.SumRadial
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The auxiliary polynomial for distance squared is used only in the
radial test. The Jacobian identity uses the exact position square. -/
public section
noncomputable section
namespace SJSUPacked.SumTest
open Set SJSUAnalysis SJSUAnalysis.Edge

structure Squares where
  sun : Fin 3 → List ℤ
  pair : Fin 3 → Fin 3 → List ℤ

@[expose] def jacSum (d : Line) (p : Aux) (i k : Fin 2) :=
  weighted (square d*pack (p.j i k)*2^64 - pack p.w*factorInt d i k) 220 480 2 (10^19)

structure EdgeSum (d : Line) (s : List ℤ) (m : ℤ) (star : Bool) (p : Aux) : Prop where
  radial : RadiusTest d s p.w m star
  grid : ∀ i k, checked (p.j i k) 42 99 = true
  test : ∀ i k, jacSum d p i k = true

@[expose] def edge (s : List ℤ) (p : Aux) : EdgeData 2 :=
  ⟨radius s p.w,action p.j⟩

variable {x v : Plane} {d u z : Line} {s : List ℤ} {κ : ℝ} {m : ℤ} {star : Bool} {p : Aux}

theorem EdgeSum.entry (h : EdgeSum d s m star p) (seg : Segment x v d u z)
    (i k : Fin 2) {t : ℝ} (ht : t ∈ window) :
    |sqLen (x t)*actual (p.j i k) 96 t - actual p.w 160 t*factor (x t) i k| ≤
      2/10^19 := by
  have hh := ((seg.squares.mul (Code.checked_num 96 (h.grid i k))).promote 64).sub
    ((Code.checked_num 160 h.radial.weight).mul (factor_code seg i k))
  have he := hh.total_error (by decide +kernel) (by decide +kernel) (h.test i k) (window_abs ht)
  exact he.trans (by norm_num)

theorem EdgeSum.pass (h : EdgeSum d s m star p) (seg : Segment x v d u z)
    (hk : κ ∈ Icc (39:ℝ) 40) (hm : |κ - (m:ℝ)/2^160| ≤ 1/2^160) :
    EdgeTest κ planarTolerance (lower star) x (edge s p) := by
  refine ⟨h.radial.pass seg hk hm,?_⟩
  intro t ht y
  have hh : 0 ≤ planarTolerance.jacobian := by norm_num [planarTolerance]
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg hh (norm_nonneg y))).mpr
  intro i
  rw [Pi.sub_apply,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,Real.norm_eq_abs]
  let r (k : Fin 2) := sqLen (x t)*actual (p.j i k) 96 t - actual p.w 160 t*factor (x t) i k
  have hb (k : Fin 2) : |r k*y k| ≤ 2/10^19*‖y‖ := by
    rw [abs_mul]
    apply mul_le_mul (h.entry seg i k ht) _ (abs_nonneg _) (by norm_num)
    simpa only [Real.norm_eq_abs] using norm_le_pi_norm y k
  have he : sqLen (x t)*action p.j t y i - actual p.w 160 t*M (x t) y i =
      r 0*y 0 + r 1*y 1 := by
    rw [action,factor_action]
    dsimp [r]
    ring
  change |sqLen (x t)*action p.j t y i - actual p.w 160 t*M (x t) y i| ≤ _
  rw [he]
  apply (abs_add_le _ _).trans
  apply (add_le_add (hb 0) (hb 1)).trans
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (by norm_num [planarTolerance]) (norm_nonneg _)

@[expose] def edges (b : Squares) (f : Family) : EdgeFamily 2 where
  star i := edge (b.sun i) (f.sun i)
  pair i k := edge (b.pair i k) (f.pair i k)

structure EdgeSums (q : Track) (m : ℤ) (b : Squares) (f : Family) : Prop where
  sun : ∀ i, EdgeSum (coded q i) (b.sun i) m true (f.sun i)
  pair : ∀ i k, i ≠ k → EdgeSum (coded q i-coded q k) (b.pair i k) m false (f.pair i k)

theorem EdgeSums.pass {q : Track} {b : Squares} {f : Family} {j : PathData 2}
    (h : EdgeSums q m b f) (hg : OnGrid q 74 165) (hx : j.center = arc q 160)
    (hk : κ ∈ Icc (39:ℝ) 40) (hm : |κ - (m:ℝ)/2^160| ≤ 1/2^160) :
    EdgeTests κ planarTolerance (edges b f) j := by
  constructor
  · intro i
    simp only [nominal,hx]
    exact (h.sun i).pass (point_segment hg i) hk hm
  intro i k ne
  unfold relative nominal
  rw [hx]
  exact (h.pair i k ne).pass (point_pair hg i k) hk hm

end SJSUPacked.SumTest
end
