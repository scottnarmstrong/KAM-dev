/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Tensor.ColumnProof
import Mathlib.Tactic.NormNum

/-!
For each ordered pair of columns the checked coefficients imply an
error of at most 5 × 10⁻¹³ for the actual Newtonian force. In particular
the polynomial equations use all three mutual interactions and the
acceleration of the Sun.
-/

public section
noncomputable section
namespace SJSUQuadratic.Tensor
open SJSUAnalysis SJSUAnalysis.PlanarModel SJSUPacked
open SJSUReplay (Jet all2_true all3_true all12_true)

variable {d : Jet} {h : Factors} {z : Mixed} {t : ℝ}

theorem mixed_grid (test : valid d h z = true) (i j : Idx) : OnGrid (z i j) 48 99 := by
  obtain ⟨_,hg⟩ := Bool.and_eq_true _ _ |>.mp test
  intro k a
  exact (Bool.and_eq_true _ _ |>.mp
    (all2_true (all3_true (all12_true (all12_true hg i) j) k) a)).1

theorem middle_column (p : Giga.Probes SJSUReplay.solar massesI d.x d.y d.family d.squares)
    (test : valid d h z = true) (ht : t ∈ window) (i j : Idx) :
    ‖approximateTangent (SumTest.edges d.squares d.family) (mass massesI) t (atTime (z i j) 96 t) +
      approximate (h.values t) (mass massesI) (atTime (d.y i) 96 t) (atTime (d.y j) 96 t) -
      atTime (speed (speed (z i j))) 96 t‖ ≤ 1/(3*10^12) := by
  have hh := mixed_grid test i j
  obtain ⟨ok,hg⟩ := Bool.and_eq_true _ _ |>.mp test
  apply config_bound (by norm_num)
  intro k a
  have hv := all2_true (all3_true (all12_true (all12_true hg i) j) k) a
  rw [Bool.and_eq_true] at hv
  exact entry_pass (p.frameGrid i) (p.frameGrid j) hh p.tests ok k a hv.2 ht

private theorem same : MassTest (l^2) c (mass massesI) strictTolerance := by
  rw [mass_matches]
  exact SJSUReplay.Giga.strictMasses

theorem single_column (p : Giga.Probes SJSUReplay.solar massesI d.x d.y d.family d.squares)
    (test : valid d h z = true) (ht : t ∈ window) (i j : Idx) :
    ‖tangent (l^2) c (atTime d.x 160 t) (atTime (z i j) 96 t) +
      curvature (l^2) c (atTime d.x 160 t) (atTime (d.y i) 96 t) (atTime (d.y j) 96 t) -
      atTime (speed (speed (z i j))) 96 t‖ ≤ 1/(2*10^12) := by
  have hv := middle_column p test ht i j
  have hh := mixed_grid test i j
  have hd := p.valid masses.gm solar_matches mass_size
  have ok := (Bool.and_eq_true _ _ |>.mp test).1
  exact column_error (j := path d.data) (u := atTime (d.y i) 96 t)
    (v := atTime (d.y j) 96 t) (z := atTime (z i j) 96 t)
    ht hd.edges same (verified p ok ht)
    (Ten.position_col (p.frameGrid i) ht) (Ten.position_col (p.frameGrid j) ht)
    ((Ten.position_col hh ht).trans (by norm_num)) hv

end SJSUQuadratic.Tensor
end
