/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Shift.Paths
public import SJSUFull.Shift.Charge
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
The center can be specified in terms of the exact trajectory or a recorded
vertex. Only the small central error is charged when using the trajectory.
-/

public section
noncomputable section
namespace SJSUShift
open SJSUAnalysis SJSUShear
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {A : E → E} {T n k : ℕ} {s ε D U V : ℝ}
variable {v : ℕ → Vertex E} {j : ℕ → Jet E} {x : ℝ → E × E} {y : E × E}
variable {B C r : ℕ → ℝ} (m : Range T n s ε D U V)
include m

theorem from_vertex (h : Mesh A (4*T) v j ε D 1 (limit T) (fun _ ↦ U) (fun _ ↦ V))
    (hk : k ≤ 4*T) (hy : ‖y - (v k).center‖ ≤ physical s) :
    Inside (v k) y (initial s) := by
  have hc := h.control k hk
  apply hc.start
  exact (mul_le_mul_of_nonneg_left hy hc.C_nonneg).trans
    ((le_add_of_nonneg_left (m.scale.radii hk).1).trans (m.inside hk))

theorem from_solution (h : Chain A (4*T) v j B C r ε D 1 U V)
    (bnd : Caps B C T) (hk : k ≤ 4*T)
    (sol : Follows A x 0 (years (4*T))) (init : ‖x 0 - (v 0).center‖ ≤ U)
    (hy : ‖y - x (years k)‖ ≤ physical s) :
    Inside (v k) y (initial s) := by
  have c := central h bnd m.scale m.precision
  have c0 := h.control 0 (Nat.zero_le _)
  have h0 := c0.start ((mul_le_mul_of_nonneg_left init c0.C_nonneg).trans
    (m.scale.initial (bnd.inverse 0 (Nat.zero_le _)) c0.C_nonneg m.precision))
  obtain ⟨w,hw,hh⟩ := c.vertex h0 hk rfl (sol.restrict (years_mono hk))
  have hc := (mesh h bnd.frame bnd.inverse).control k hk
  refine hc.recenter hw ?_ (m.inside hk)
  rw [← hh]
  simpa only [sub_sub_sub_cancel_right] using hy

end SJSUShift
end
