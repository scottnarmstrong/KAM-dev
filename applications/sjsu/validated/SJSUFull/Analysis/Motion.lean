/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Analysis.Perturbation
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Observable paths and their derivative identities for a four-body motion. -/
public section
noncomputable section
namespace SJSUAnalysis.Orbital
open Set Edge
variable {d : ℕ} {a b κ t : ℝ} {c : Fin 3 → ℝ} {x : ℝ → State d}

@[expose] def position (x : ℝ → State d) (i : Fin 3) (t : ℝ) := (x t).1 i
@[expose] def velocity (x : ℝ → State d) (i : Fin 3) (t : ℝ) := (x t).2 i
@[expose] def acceleration (κ : ℝ) (c : Fin 3 → ℝ) (x : ℝ → State d) (i : Fin 3) (t : ℝ) :=
  newton κ c (x t).1 i
@[expose] def variationForce (κ : ℝ) (c : Fin 3 → ℝ) (x : ℝ → State d) (i : Fin 3) (t : ℝ) :=
  perturb (gm κ c i) (position x i t) (acceleration κ c x i t)
@[expose] def inverseAxis (κ : ℝ) (c : Fin 3 → ℝ) (x : ℝ → State d) (i : Fin 3) (t : ℝ) :=
  alpha (gm κ c i) (position x i t) (velocity x i t)
@[expose] def vector (κ : ℝ) (c : Fin 3 → ℝ) (x : ℝ → State d) (i : Fin 3) (t : ℝ) :=
  eccVec (gm κ c i) (position x i t) (velocity x i t)

structure Motion (κ : ℝ) (c : Fin 3 → ℝ) (x : ℝ → State d) (a b : ℝ) : Prop where
  physics : Physical κ c
  follows : Follows (newton κ c) x a b
  positive : ∀ t ∈ Icc a b, ∀ i, 0 < len (position x i t)

namespace Motion
variable (h : Motion κ c x a b)
include h

theorem restrict {r s : ℝ} (hr : a ≤ r) (hs : s ≤ b) : Motion κ c x r s :=
  ⟨h.physics,(h.follows.right hr).restrict hs,
    fun u hu ↦ h.positive u (Icc_subset_Icc hr hs hu)⟩

theorem dq (ht : t ∈ Icc a b) (i : Fin 3) :
    HasDerivWithinAt (position x i) (velocity x i t) (Icc a b) t :=
  hasDerivWithinAt_pi.mp
    ((ContinuousLinearMap.fst ℝ (Configuration d)
      (Configuration d)).hasFDerivAt.comp_hasDerivWithinAt
      t (h.follows t ht)) i

theorem dv (ht : t ∈ Icc a b) (i : Fin 3) :
    HasDerivWithinAt (velocity x i) (acceleration κ c x i t) (Icc a b) t :=
  hasDerivWithinAt_pi.mp
    ((ContinuousLinearMap.snd ℝ (Configuration d)
      (Configuration d)).hasFDerivAt.comp_hasDerivWithinAt
      t (h.follows t ht)) i

theorem dAlpha (ht : t ∈ Icc a b) (i : Fin 3) :
    HasDerivWithinAt (inverseAxis κ c x i)
      (alphaRate (gm κ c i) (velocity x i t) (variationForce κ c x i t)) (Icc a b) t :=
  alpha_deriv (h.physics.pos _) (h.dq ht i) (h.dv ht i) (h.positive _ ht i)

theorem dVector (ht : t ∈ Icc a b) (i : Fin 3) :
    HasDerivWithinAt (vector κ c x i)
      (eccRate (gm κ c i) (position x i t) (velocity x i t) (variationForce κ c x i t))
      (Icc a b) t :=
  ecc_deriv (h.physics.pos _) (h.dq ht i) (h.dv ht i) (h.positive _ ht i)

theorem continuousAlpha (i : Fin 3) : ContinuousOn (inverseAxis κ c x i) (Icc a b) :=
  fun _ ht ↦ (h.dAlpha ht i).continuousWithinAt

theorem continuousEcc (i : Fin 3) :
    ContinuousOn (fun s ↦ len (vector κ c x i s)) (Icc a b) := by
  have hc : ContinuousOn (vector κ c x i) (Icc a b) :=
    fun _ ht ↦ (h.dVector ht i).continuousWithinAt
  have hs : ContinuousOn (fun s ↦ sqLen (vector κ c x i s)) (Icc a b) :=
    continuousOn_finsetSum _ (fun k _ ↦ (continuousOn_pi.mp hc k).pow 2)
  exact hs.sqrt

end Motion

theorem motion_of_apart (h : Physical κ c) (dx : Follows (newton κ c) x a b)
    (apart : ∀ t ∈ Icc a b, Apart (x t).1 2 1) : Motion κ c x a b :=
  ⟨h,dx,fun _ ht i ↦ lt_of_lt_of_le (by norm_num)
    (((apart _ ht).1 i).trans (norm_le_len _))⟩

end SJSUAnalysis.Orbital
end
