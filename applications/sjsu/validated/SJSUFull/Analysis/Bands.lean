/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Analysis.RateBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Algebraic consequences of bounds on two osculating elements. -/
public section
noncomputable section
namespace SJSUAnalysis.Orbital
open Set Edge
variable {d : ℕ} {γ : ℝ} {q v : Vec d}

structure Band where
  lo : ℝ
  hi : ℝ
  emin : ℝ
  emax : ℝ

@[expose] def Band.peri (b : Band) := b.lo*(1-b.emax)
@[expose] def Band.apo (b : Band) := b.hi*(1+b.emax)

structure Allowed (b : Band) : Prop where
  low : 0 < b.lo
  high : 0 < b.hi
  max : b.emax < 1

/-- All four bounds, including the possibly zero lower eccentricity. -/
structure Within (b : Band) (γ : ℝ) (q v : Vec d) : Prop where
  pos : 0 < alpha γ q v
  axis : Orbital.axis γ q v ∈ Icc b.lo b.hi
  ecc : Orbital.ecc γ q v ∈ Icc b.emin b.emax

/-- The preliminary region used in continuous induction. -/
structure Guarded (b : Band) (γ : ℝ) (q v : Vec d) : Prop where
  low : 1/b.hi ≤ alpha γ q v
  high : alpha γ q v ≤ 1/b.lo
  ecc : Orbital.ecc γ q v ≤ b.emax

structure Strict (b : Band) (γ : ℝ) (q v : Vec d) : Prop where
  low : 1/b.hi < alpha γ q v
  high : alpha γ q v < 1/b.lo
  ecc : Orbital.ecc γ q v < b.emax

variable {b : Band}

theorem Strict.guarded (h : Strict b γ q v) : Guarded b γ q v :=
  ⟨h.low.le,h.high.le,h.ecc.le⟩

theorem Allowed.peri (h : Allowed b) : 0 < b.peri := mul_pos h.low (sub_pos.mpr h.max)

theorem Within.guarded (h : Within b γ q v) (hb : Allowed b) : Guarded b γ q v := by
  constructor
  · exact (div_le_iff₀ hb.high).mpr (by
      have z := (div_le_iff₀ h.pos).mp h.axis.2
      linarith only [z])
  · exact (le_div_iff₀ hb.low).mpr (by
      have z := (le_div_iff₀ h.pos).mp h.axis.1
      linarith only [z])
  · exact h.ecc.2

theorem Guarded.pos (h : Guarded b γ q v) (hb : Allowed b) : 0 < alpha γ q v :=
  lt_of_lt_of_le (one_div_pos.mpr hb.high) h.low

theorem Guarded.axes (h : Guarded b γ q v) (hb : Allowed b) :
    axis γ q v ∈ Icc b.lo b.hi := by
  constructor
  · exact (le_div_iff₀ (h.pos hb)).mpr (by
      have z := (le_div_iff₀ hb.low).mp h.high
      linarith only [z])
  · exact (div_le_iff₀ (h.pos hb)).mpr (by
      have z := (div_le_iff₀ hb.high).mp h.low
      linarith only [z])

theorem Guarded.radii (h : Guarded b γ q v) (hb : Allowed b)
    (hg : 0 < γ) (hq : 0 < len q) : len q ∈ Icc b.peri b.apo := by
  have he := lt_of_le_of_lt h.ecc hb.max
  have hv := radial hg hq (h.pos hb) he
  have ha := h.axes hb
  have hp := hb.low.le.trans ha.1
  constructor
  · exact le_trans (mul_le_mul ha.1 (sub_le_sub_left h.ecc _)
      (sub_nonneg.mpr hb.max.le) hp) hv.1
  · exact hv.2.trans (mul_le_mul ha.2 (add_le_add (le_refl _) h.ecc)
      (add_nonneg zero_le_one (ecc_nonneg _ _ _)) hb.high.le)

theorem Guarded.speed {V : ℝ} (h : Guarded b γ q v) (hb : Allowed b)
    (hg : γ ∈ Icc (39:ℝ) 40) (hq : 0 < len q) (hv : 0 ≤ V)
    (hV : 40*(1+b.emax)/b.peri ≤ V^2) : len v ≤ V := by
  have hk : 0 < γ := by linarith only [hg.1]
  have hr := h.radii hb hk hq
  have he := add_nonneg zero_le_one (ecc_nonneg γ q v)
  have hc := add_le_add (le_refl (1:ℝ)) h.ecc
  apply le_of_sq_le_sq _ hv
  apply (speed_bound hk hq (h.pos hb) (h.ecc.trans_lt hb.max)).trans
  exact ((div_le_div_of_nonneg_right (mul_le_mul hg.2 hc he (by norm_num)) hq.le).trans
    (div_le_div_of_nonneg_left (mul_nonneg (by norm_num) (he.trans hc)) hb.peri hr.1)).trans hV

theorem Strict.of_axis (ha : 0 < alpha γ q v) (hb : Allowed b)
    (hl : b.lo < axis γ q v) (hu : axis γ q v < b.hi) (he : Orbital.ecc γ q v < b.emax) :
    Strict b γ q v := by
  refine ⟨(div_lt_iff₀ hb.high).mpr ?_, (lt_div_iff₀ hb.low).mpr ?_,he⟩
  · linarith only [(div_lt_iff₀ ha).mp hu]
  · linarith only [(lt_div_iff₀ ha).mp hl]

end SJSUAnalysis.Orbital
end
