/-
Copyright (c) 2026. All rights reserved.
-/
module
public import SS9.Barycentric
public import SS9.Trace
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel

/-!
# Existence and uniqueness in the inertial barycentric frame

The relative equations determine the accelerations of all masses.
Once two absolute solutions have the same relative motion and initial
state, their velocities and then their positions agree.
-/
@[expose] public section
noncomputable section
namespace SS9.Barycentric
open Set

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {T : ℝ}

def phaseMap (L : E →L[ℝ] F) (x : E × E) : F × F := (L x.1,L x.2)

theorem map_orbit {A : E → E} {B : F → F} (L : E →L[ℝ] F)
    (commute : ∀ u, L (A u) = B (L u)) {x : ℝ → E × E} (hx : Follows A x 0 T) :
    Follows B (fun t ↦ phaseMap L (x t)) 0 T := by
  intro t ht
  have a := (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivWithinAt t (hx t ht)
  have b := (ContinuousLinearMap.snd ℝ E E).hasFDerivAt.comp_hasDerivWithinAt t (hx t ht)
  have q := L.hasFDerivAt.comp_hasDerivWithinAt t a
  have v := L.hasFDerivAt.comp_hasDerivWithinAt t b
  change HasDerivWithinAt _ (L (A (x t).1)) _ _ at v
  rw [commute] at v
  exact q.prodMk v

private theorem eq_of_same_deriv {x y v : ℝ → E} (first : x 0 = y 0)
    (dx : ∀ t ∈ Icc 0 T, HasDerivWithinAt x (v t) (Icc 0 T) t)
    (dy : ∀ t ∈ Icc 0 T, HasDerivWithinAt y (v t) (Icc 0 T) t) :
    EqOn x y (Icc 0 T) := by
  have e (t : ℝ) (ht : t ∈ Icc 0 T) :
      HasDerivWithinAt (fun s ↦ x s - y s) (0:E) (Icc 0 T) t := by
    have h := (dx t ht).sub (dy t ht)
    rw [sub_self] at h
    exact h
  intro t ht
  have H := norm_image_sub_le_of_norm_deriv_le_segment' e (C := 0)
    (fun _ _ ↦ norm_zero.le) t ht
  simp only [first,sub_self,sub_zero,zero_mul] at H
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm H (norm_nonneg _)))

theorem eq_of_same_accel {A : E → E} {x y : ℝ → E × E}
    (first : x 0 = y 0) (dx : Follows A x 0 T) (dy : Follows A y 0 T)
    (h : ∀ t ∈ Icc 0 T, A (x t).1 = A (y t).1) :
    EqOn x y (Icc 0 T) := by
  have v : EqOn (fun t ↦ (x t).2) (fun t ↦ (y t).2) (Icc 0 T) := by
    apply eq_of_same_deriv (v := fun t ↦ A (x t).1) (congrArg Prod.snd first)
    · exact fun t ht ↦ (ContinuousLinearMap.snd ℝ E E).hasFDerivAt.comp_hasDerivWithinAt t (dx _ ht)
    · intro t ht
      rw [h t ht]
      exact (ContinuousLinearMap.snd ℝ E E).hasFDerivAt.comp_hasDerivWithinAt t (dy _ ht)
  have q : EqOn (fun t ↦ (x t).1) (fun t ↦ (y t).1) (Icc 0 T) := by
    apply eq_of_same_deriv (v := fun t ↦ (x t).2) (congrArg Prod.fst first)
    · exact fun t ht ↦ (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivWithinAt t (dx _ ht)
    · intro t ht
      rw [show (x t).2 = (y t).2 from v ht]
      exact (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivWithinAt t (dy _ ht)
  exact fun _ ht ↦ Prod.ext (q ht) (v ht)

variable {n d : ℕ} {c : Fin n → ℝ} {κ : ℝ}

theorem acceleration_relative (κ : ℝ) (c : Fin n → ℝ) (u : Full n d) :
    absolute κ c (place c (relative u)) = absolute κ c u := by
  simp only [absolute,place,relative,add_sub_cancel_right,add_sub_add_right_eq_sub,
    sub_sub_sub_cancel_right]

def embed (c : Fin n → ℝ) (x : RelativeState n d) : Phase n d := phaseMap (placeMap c) x

def observe (u : Phase n d) : RelativeState n d := phaseMap (relativeMap d) u

theorem observe_embed (c : Fin n → ℝ) (x : RelativeState n d) : observe (embed c x) = x :=
  Prod.ext (relative_place c _) (relative_place c _)

def Inertial (κ : ℝ) (c : Fin n → ℝ) (x₀ : RelativeState n d) (T : ℝ) : Prop :=
  ∃ x : ℝ → Phase n d, x 0 = embed c x₀ ∧ Follows (absolute κ c) x 0 T ∧
    (∀ y, y 0 = embed c x₀ → Follows (absolute κ c) y 0 T → EqOn x y (Icc 0 T)) ∧
    ∀ t ∈ Icc 0 T, barycenter c (x t).1 = 0 ∧ barycenter c (x t).2 = 0 ∧
      Separated (relative (x t).1)

theorem reconstruct {x₀ : RelativeState n d} (mass : MassBound c)
  {x : ℝ → RelativeState n d} (hx : x 0 = x₀)
    (dx : Follows (newton κ c) x 0 T)
    (unique : ∀ y, y 0 = x₀ → Follows (newton κ c) y 0 T → EqOn x y (Icc 0 T))
    (safe : ∀ t ∈ Icc 0 T, Separated (x t).1) : Inertial κ c x₀ T := by
  have full : Follows (absolute κ c) (fun t ↦ embed c (x t)) 0 T :=
    map_orbit (placeMap c) (absolute_law mass κ) dx
  refine ⟨fun t ↦ embed c (x t),congrArg _ hx,full,?_,?_⟩
  · intro y hy dy
    have u : Follows (newton κ c) (fun t ↦ observe (y t)) 0 T :=
      map_orbit (relativeMap d) (relative_law κ c) dy
    have eq := unique _ ((congrArg observe hy).trans (observe_embed c _)) u
    apply eq_of_same_accel ((congrArg (embed c) hx).trans hy.symm) full dy
    intro t ht
    have p : (x t).1 = relative (y t).1 := congrArg Prod.fst (eq ht)
    change absolute κ c (place c (x t).1) = _
    rw [p,acceleration_relative]
  · intro t ht
    refine ⟨at_rest mass _,at_rest mass _,?_⟩
    change Separated (relative (place c (x t).1))
    rw [relative_place]
    exact safe _ ht

theorem short_inertial {z : Coeff.Trace} {N : ℕ} (r : z.Test Coeff.shortLimits N 125000)
    (x₀ : State 3) (box : ‖x₀ - initial‖ ≤ 1/10^27) :
    Inertial (32^2*Data.kappa) Data.masses x₀ 125000 := by
  obtain ⟨x,hx,dx,unique,safe,_⟩ := Coeff.short_of_trace r x₀ box
  exact reconstruct Data.parameters.mass hx dx unique safe

theorem million_inertial {z : Coeff.Trace} {N : ℕ} (r : z.Test Coeff.millionLimits N 1000000)
    (x₀ : State 3) (box : ‖x₀ - initial‖ ≤ 4/10^31) :
    Inertial (32^2*Data.kappa) Data.masses x₀ 1000000 := by
  obtain ⟨x,hx,dx,unique,safe⟩ := Coeff.million_of_trace r x₀ box
  exact reconstruct Data.parameters.mass hx dx unique safe

end SS9.Barycentric
end
end
