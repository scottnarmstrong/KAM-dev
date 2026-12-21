/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Kepler.Comparison
public import SJSUFull.Analysis.Bands
import Mathlib.Tactic.Linarith

/-! Sufficient scalar inequalities for a change of element convention. -/

public section
noncomputable section
namespace SJSULP
open Set SJSUAnalysis SJSUAnalysis.Edge SJSUAnalysis.Orbital

structure Limits (a b : Band) (r : ℝ) : Prop where
  positive : 0 ≤ r
  valid : Allowed b
  low : 1/b.hi ≤ 1/a.hi-r
  high : 1/a.lo+r ≤ 1/b.lo
  bottom : b.emin ≤ 0 ∨ b.emin ≤ a.emin - a.apo*r
  top : a.emax + a.apo*r ≤ b.emax

variable {a y : Band} {q b v d : Vec 2} {c B D V : ℝ}

theorem Shift.transfer (h : Shift c B D V b v d) (ha : Allowed a)
    (hu : Within a (1+c) q v) (hq : len q ≤ a.apo)
    (hl : Limits a y (error c B D V)) : Within y 1 q b := by
  have g := hu.guarded ha
  have he := abs_le.mp ((h.ecc q).trans (mul_le_mul_of_nonneg_right hq hl.positive))
  have hr := abs_le.mp (h.axis q)
  have bound : Guarded y 1 q b := by
    constructor
    · linarith only [g.low,hl.low,hr.1]
    · linarith only [g.high,hl.high,hr.2]
    · linarith only [hu.ecc.2,hl.top,he.1]
  refine ⟨bound.pos hl.valid,bound.axes hl.valid,?_,bound.ecc⟩
  rcases hl.bottom with x|x
  · exact x.trans (ecc_nonneg _ _ _)
  · linarith only [x,hu.ecc.1,he.2]

theorem speed_bound_of (h : Within a (1+c) q v) (ha : Allowed a) (hc : 0 < 1+c)
    (hq : a.peri ≤ len q) (hV : 0 ≤ V) (hs : (1+c)*(1+a.emax) ≤ V^2*a.peri) :
    len v ≤ V := by
  have hx := lt_of_lt_of_le ha.peri hq
  have hv := speed_bound hc hx h.pos (h.ecc.2.trans_lt ha.max)
  apply le_of_sq_le_sq _ hV
  refine hv.trans ((div_le_iff₀ hx).mpr ?_)
  exact (mul_le_mul_of_nonneg_left (add_le_add (le_refl _) h.ecc.2) hc.le).trans
    (hs.trans (mul_le_mul_of_nonneg_left hq (sq_nonneg _)))

end SJSULP
