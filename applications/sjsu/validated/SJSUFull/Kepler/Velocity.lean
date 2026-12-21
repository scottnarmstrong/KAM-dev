/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Kepler.Scalar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Separate the contribution of the planet itself from the indirect velocity. -/

public section
noncomputable section
namespace SJSULP
open Set SJSUAnalysis SJSUAnalysis.Edge SJSUAnalysis.Orbital
open SJSUAnalysis.PlanarModel SJSUAnalysis.Canonical

@[expose] def bary (p : Configuration 2) (i : Fin 3) : Vec 2 := (1/ν i) • p i
@[expose] def shift (p : Configuration 2) := μ • ∑ i, p i
@[expose] def other (p : Configuration 2) (i : Fin 3) := shift p - c i • bary p i

theorem positive (i : Fin 3) : 0 < c i := by
  rw [scaling.masses]
  exact mul_pos scaling.small (scaling.positive i)

theorem scaled_momentum (p : Configuration 2) (i : Fin 3) :
    c i • bary p i = μ • p i := by
  have hn := scaling.positive i
  rw [bary,smul_smul,scaling.masses,
    show μ*ν i*(1/ν i) = μ by field_simp]

theorem fresh (p : Configuration 2) :
    reflex c (speed μ ν p) = shift p := by
  have h : Scaling 1 μ ν c :=
    ⟨zero_lt_one,scaling.small,scaling.positive,scaling.masses⟩
  simpa only [one_smul,one_mul,shift] using h.reflex_speed p

theorem common_bound {p : Configuration 2} (hv : ∀ i, len (speed μ ν p i) ≤ V i) :
    len (shift p) ≤ H := by
  have hs : (0 : ℝ) ≤ ∑ j, c j :=
    Finset.sum_nonneg fun j _ => (positive j).le
  rw [← fresh,reflex,len_smul]
  apply le_trans (scaled (one_le hs) (le_refl _) (len_nonneg _))
  apply le_trans _ Hbound
  apply le_trans (len_sum _ _) _
  apply Finset.sum_le_sum
  intro i _
  rw [len_smul,abs_of_pos (positive i)]
  exact mul_le_mul_of_nonneg_left (hv i) (positive i).le

theorem bary_bound {p : Configuration 2} (hv : ∀ i, len (speed μ ν p i) ≤ V i)
    (i : Fin 3) : len (bary p i) ≤ B i := by
  have he : bary p i = speed μ ν p i - shift p := (add_sub_cancel_right _ _).symm
  rw [he]
  exact (len_sub _ _).trans (add_le_add (hv i) (common_bound hv))

theorem other_eq (p : Configuration 2) (i : Fin 3) :
    other p i = ∑ j ∈ Finset.univ.erase i, c j • bary p j := by
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ _),other]
  congr 1
  simp only [shift,scaled_momentum,Finset.smul_sum]

theorem indirect {p : Configuration 2} (hb : ∀ j, len (bary p j) ≤ B j)
    (i : Fin 3) : len (other p i) ≤ D i := by
  rw [other_eq,D,← Finset.sum_erase_eq_sub (Finset.mem_univ i)]
  apply le_trans (len_sum _ _) _
  apply Finset.sum_le_sum
  intro j _
  rw [len_smul,abs_of_pos (positive j)]
  exact mul_le_mul_of_nonneg_left (hb j) (positive j).le

theorem shift_data {p : Configuration 2} (hv : ∀ i, len (speed μ ν p i) ≤ V i)
    (i : Fin 3) : Shift (c i) (B i) (D i) (V i)
      (bary p i) (speed μ ν p i) (other p i) := by
  refine ⟨(positive i).le,?_,bary_bound hv i,indirect (bary_bound hv) i,hv i⟩
  rw [other,add_smul,one_smul,add_assoc,add_sub_cancel]
  rfl

end SJSULP
