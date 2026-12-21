/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Polynomial.Connections
import Mathlib.Tactic.NormNum

/-! Two endpoint estimates for each of the longer polynomials. -/

public section
noncomputable section
namespace SJSUPacked.Ten
open SJSUAnalysis

structure Connections (x : Track) (y : Table) (u v : Corner) : Prop where
  center : Meet x 80 165 u.z v.z
  frame : ∀ j, Meet (y j) 48 99 (byColumn u.F j) (byColumn v.F j)

theorem Connections.joins {x : Track} {y : Table} {u v : Corner}
    (h : Connections x y u v) (κ : ℝ) (m : Fin 3 → ℝ) :
    Joins ((stepPath x y).jet κ m) (readCorner u) (readCorner v) (2*(1/2^160)) (24/2^96) := by
  refine ⟨h.center.start 160,?_,?_,?_,by norm_num⟩
  · change columnsMap _ = columnsMap _
    exact congrArg columnsMap (funext fun j ↦ (h.frame j).start 96)
  · exact (h.center.finish 160).trans (by norm_num)
  intro w
  change ‖combine (fun i ↦ arc (y i) 96 (1/4)) w -
    combine (fun j ↦ readPoint (byColumn v.F j) 96) w‖ ≤ _
  rw [combined_sub]
  exact (combined_bound (fun j ↦ (h.frame j).finish 96) w).trans_eq (by norm_num)

end SJSUPacked.Ten
end
