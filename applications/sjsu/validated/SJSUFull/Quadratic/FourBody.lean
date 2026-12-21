/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Quadratic.Input
public import SJSUFull.Bridge.FullSJSU
import Mathlib.Tactic.NormNum

/-!
The four-body implications for quadratic charts. The hypotheses on the
proposed numerical data have to be checked separately. No long run is
closed by these results.
-/

public section
noncomputable section
namespace SJSUQuadratic.Planar
open SJSUAnalysis SJSUAnalysis.Orbital SJSUAnalysis.PlanarRecords
open SJSUAnalysis.PlanarModel SJSUAnalysis.PlanarBridge

theorem projected {a b : Trace} {r s : ℝ} (ha : checks a) (hb : checks b)
    {z : Canonical.Phase 2} (hi : a.Starts (Canonical.input l μ ν z) r)
    (hj : b.Starts (SJSUAnalysis.flip (Canonical.input l μ ν z)) s) :
    FullMillion z :=
  reconstruct scaling planarClearances
    (transfer scaling (by norm_num) (by norm_num) (million ha hb hi hj))

theorem physicalBox {ρ : ℝ} (h : Computation ρ) {z : Canonical.Phase 2}
    (hx : ‖Canonical.input l μ ν z-center‖ ≤ ρ) : FullMillion z :=
  reconstruct scaling planarClearances
    (transfer scaling (by norm_num) (by norm_num) (physical h hx))

theorem canonicalBox {ρ δ : ℝ} (h : Computation ρ) (hd : 139*δ+1/10^23 ≤ ρ)
    {z : Canonical.Phase 2} (hx : ‖z-anchor‖ ≤ δ) : FullMillion z := by
  apply physicalBox h
  exact (norm_sub_le_norm_sub_add_norm_sub _ (Canonical.input l μ ν anchor) _).trans
    ((add_le_add (lipschitz hx) anchor_near).trans hd)

theorem exactOrbit {ρ : ℝ} (h : Computation ρ) (hp : 0 ≤ ρ) :
    FullMillion (fromPhysical l ν c center) := by
  apply physicalBox h
  rw [physical_inverse scaling,sub_self,norm_zero]
  exact hp

end SJSUQuadratic.Planar
end
