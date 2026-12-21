/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Directions.Rows
public import SJSUFull.Replay.Controls
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
Use part of the initial radius for a correlated change in the physical
coordinates. The remaining radius pays for an arbitrary perturbation,
the rounding error at the epoch and the error in the proposed preimage.
-/

public section
noncomputable section
namespace SJSUDirections
open SJSUAnalysis SJSUAnalysis.PlanarRecords
open SJSUPacked SJSUReplay SJSUReplay.Restarted

/-- At parameter zero the full physical cube is available. Even at the
boundary of the parameter cube a physical radius of 10⁻²² remains. -/
@[expose] def margin (u : Phase) := 1/10^21 - 9/10^22 * ‖u‖

theorem margin_min {u : Phase} (hu : ‖u‖ ≤ 1) : 1/10^22 ≤ margin u := by
  unfold margin
  linarith

theorem sufficient (rev : Bool) (u : Phase) :
    (cap rev:ℝ)/10^17 * ‖u‖ +
      recordC (summary rev).peakStart * (margin u + 1/2^160 + 1/10^25 * ‖u‖) ≤
        start (summary rev) := by
  have hc : (cap rev:ℝ)/10^17 + recordC (summary rev).peakStart * (1/10^25) ≤
      recordC (summary rev).peakStart * (9/10^22) := by
    cases rev <;> norm_num [cap,summary,PlanarSummary.forwardSummary,
      PlanarSummary.backwardSummary,recordC]
  unfold margin start
  linarith only [mul_le_mul_of_nonneg_right hc (norm_nonneg u)]

theorem remainder (x z z' d v u : Phase) (hx : ‖x - z - d‖ ≤ margin u)
    (hz : ‖z-z'‖ ≤ 1/2^160) (hd : ‖d-v‖ ≤ 1/10^25 * ‖u‖) :
    ‖x-z'-v‖ ≤ margin u + 1/2^160 + 1/10^25 * ‖u‖ := by
  rw [show x-z'-v = (x-z-d)+(z-z')+(d-v) by abel]
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add hx hz)) hd)

theorem entry {a : Series} {n : ℕ} {rev : Bool} (p : Restarted a rev n)
    (hn : n ≤ 4000000) {X W : MatrixI} (h : check rev X (a.node 0).f W = true)
    {z x u : Phase} (hz : ‖z-readPoint (a.node 0).z 160‖ ≤ 1/2^160)
    (hx : ‖x-z-orient rev (readMap X 100 u)‖ ≤ margin u) :
    Inside (value a 0) x (radius a rev 0) := by
  have m := p.measured hn
  have c := p.controlled (Nat.zero_le _)
  have hh := p.first
  simp only [starts,Bool.and_eq_true,decide_eq_true_eq] at hh
  have hc : C a 0 ≤ recordC (summary rev).peakStart := monotoneC hh.1.2
  obtain ⟨hw,hd⟩ := check_bounds h u
  let w := readMap W 100 u
  let b := value a 0
  have he : ‖x - b.center - b.frame w‖ ≤ margin u + 1/2^160 + 1/10^25 * ‖u‖ :=
    remainder x z b.center _ (b.frame w) u hx hz hd
  obtain ⟨v,hv,hv'⟩ := c.solve (x-b.center-b.frame w)
  rw [Restarted.radius,R,(accumulation hn m).initial]
  refine ⟨w+v,(norm_add_le _ _).trans ?_,?_⟩
  · apply le_trans _ (sufficient rev u)
    have hpos := c.C_nonneg.trans hc
    exact add_le_add hw (hv'.trans ((mul_le_mul_of_nonneg_right hc (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_left he hpos)))
  rw [map_add,hv]
  change x-b.center = b.frame w + (x-b.center-b.frame w)
  abel

end SJSUDirections
end
