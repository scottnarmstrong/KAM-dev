/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Kepler.Velocity
public import SJSUFull.Bridge.PlanarTransfer
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Recover the velocity bounds directly from the physical elements. -/

public section
noncomputable section
namespace SJSULP
open Set SJSUAnalysis SJSUAnalysis.Edge SJSUAnalysis.Orbital SJSUAnalysis.Canonical
open SJSUAnalysis.PlanarModel SJSUAnalysis.PlanarRecords
open KAM.Planetary.StrongAMD

variable {z : Phase 2}

theorem osc_axis {g : ℝ} (hg : 0 < g) (q v : Vec 2) (hq : 0 < len q) :
    -g/(2*(sqLen v/2 - g/len q)) = axis g q v := by
  have he : 2*(sqLen v/2 - g/len q) = -g*alpha g q v := by
    unfold alpha
    field_simp
    ring
  rw [he,axis,← mul_div_mul_left 1 (alpha g q v) (neg_ne_zero.mpr hg.ne'),mul_one]

theorem state_bound (h : PlanarBridge.Elements ν μ bands z) (i : Fin 3) :
    Within (bands i) (1+c i) (blocks z.1 i) (speed μ ν (blocks z.2) i) ∧
    len (blocks z.1 i) ∈ Icc (bands i).peri (bands i).apo := by
  let q := blocks z.1 i
  let v := speed μ ν (blocks z.2) i
  have hq : len q ∈ Icc (bands i).peri (bands i).apo := (h i).2.2
  have hpos := (finalAllowed i).peri.trans_le hq.1
  have hg := parameter_pos scaling i
  have ha := (h i).1
  change -(1+μ*ν i)/(2*(sqLen v/2-(1+μ*ν i)/len q)) ∈ _ at ha
  rw [osc_axis hg q v hpos] at ha
  have hat : 0 < axis (1+μ*ν i) q v := (finalAllowed i).low.trans_le ha.1
  have hp : 0 < alpha (1+μ*ν i) q v := one_div_pos.mp hat
  have he : oscEccVector ν μ z i = eccVec (1+μ*ν i) q v :=
    ecc_osc hg hpos v
  have hs := (h i).2.1
  rw [oscEcc,he] at hs
  rw [scaling.masses]
  exact ⟨⟨hp,ha,hs⟩,hq⟩

theorem unperturbed (h : PlanarBridge.Elements ν μ bands z) (i : Fin 3) :
    Within (target i) 1 (blocks z.1 i) (bary (blocks z.2) i) := by
  have hv (j : Fin 3) : len (speed μ ν (blocks z.2) j) ≤ V j :=
    speed_bound_of (state_bound h j).1 (finalAllowed j) (add_pos zero_lt_one (positive _))
      (state_bound h j).2.1 (Vpos j) (Vbounds j)
  exact (shift_data hv i).transfer (finalAllowed i) (state_bound h i).1
    (state_bound h i).2.2 (limits i)

end SJSULP
