/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Basis.Scaling
public import SJSUFull.Basis.Quality
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
Test the basis chosen for a million years on the forward ten-million-year
trajectory. The numerical premises on this basis only concern year 9882500.
-/

public section
noncomputable section
namespace SJSUBasis.TenForward

@[expose] def entries (j : Fin 12) : Nat :=
  [16744596,3645840,1817413,4190324,391416,1856684,
   7347631,5284673,38663960,33974108,56917387,5743029].getD j.val 0

@[expose] def rows (j : Fin 12) : Nat :=
  [91438521,108444860,291060826,152556956,231997805,7230074,
   117813383,148431842,56828272,74614346,75867764,121325540].getD j.val 0

theorem unscaled_test : 51394665227 * 1000000 ≤ total entries (fun _ => rows 2) := by
  decide +kernel

theorem scaled_test : 14596141996 * 1000000 ≤ total entries rows := by
  decide +kernel

variable {ι κ : Type*} {A : ι → ℝ → ℝ} {D : κ → ℝ → ℝ} {M N B C : ℝ}
  {y d : Vec 12} {v : Fin 12 → Vec 12}

theorem unscaled_obstruction (h : Readings entries rows y v)
    (s : Scaled y (fun _ => 1) v B C) : 51394665227 ≤ B*C := by
  have t := h.plain s 2
  have w : (51394665227 : ℝ) * 1000000 ≤ total entries (fun _ => rows 2) := by
    exact_mod_cast unscaled_test
  linarith

theorem scaled_obstruction (h : Readings entries rows y v) (s : Scaled y d v B C) :
    14596141996 ≤ B*C := by
  have t := h.diagonal s
  have w : (14596141996 : ℝ) * 1000000 ≤ total entries rows := by
    exact_mod_cast scaled_test
  linarith

theorem retain (ha : Profile A frame rate M) (hd : Profile D inverse rate N)
    (h : Readings entries rows y v) (s : Scaled y (fun _ => 1) v B C) :
    248*(M*N) < B*C := by
  linarith [continuous ha hd,unscaled_obstruction h s]

theorem rescale (ha : Profile A frame rate M) (hd : Profile D inverse rate N)
    (h : Readings entries rows y v) (s : Scaled y d v B C) :
    70*(M*N) < B*C := by
  linarith [continuous ha hd,scaled_obstruction h s]

end SJSUBasis.TenForward
end
