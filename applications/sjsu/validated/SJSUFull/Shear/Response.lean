/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Shear.Dilation
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
Test a physical position map by varying the Newtonian scale. The
calculation uses one-sided derivatives to include the endpoints.
-/

public section
noncomputable section
namespace SJSUShear
open SJSUAnalysis Set

variable {d : ℕ} {a b s t κ r : ℝ} {c : Fin 3 → ℝ} {x : ℝ → State d}

/-- A collision-free solution of the physical equations. -/
structure Orbit (κ : ℝ) (c : Fin 3 → ℝ) (x : ℝ → State d) (a b : ℝ) : Prop where
  follows : Follows (newton κ c) x a b
  star : ∀ t ∈ Icc a b, ∀ i, (x t).1 i ≠ 0
  pair : ∀ t ∈ Icc a b, ∀ i j, i ≠ j → (x t).1 i - (x t).1 j ≠ 0

/-- Only the position component of the flow is needed. -/
@[expose] def Endpoint (κ : ℝ) (c : Fin 3 → ℝ) (a b s t : ℝ)
    (Φ : State d → Configuration d) :=
  ∀ y, Orbit κ c y a b → Φ (y s) = (y t).1

theorem Orbit.dilation (h : Orbit κ c x a b) (hs : s ∈ Icc a b) (hr : 1 ≤ r) :
    Orbit κ c (scaled s r x) a b := by
  have hp : r ≠ 0 := by linarith
  refine ⟨scaled_follows h.follows hs hr,?_,?_⟩
  · intro u hu i
    exact smul_ne_zero (pow_ne_zero 2 hp) (h.star _ (oldTime_maps hs hr hu) i)
  · intro u hu i j hij
    change r^2 • (x (oldTime s r u)).1 i - r^2 • (x (oldTime s r u)).1 j ≠ 0
    rw [← smul_sub]
    exact smul_ne_zero (pow_ne_zero 2 hp) (h.pair _ (oldTime_maps hs hr hu) i j hij)

@[expose] def initial (z : State d) : State d := ((2:ℝ) • z.1,-z.2)

theorem initial_deriv (z : State d) :
    HasDerivAt (fun r ↦ dilate r z) (initial z) 1 := by
  have hq := ((hasDerivAt_id' (1:ℝ)).pow 2).smul_const z.1
  have hv := ((hasDerivAt_id' (1:ℝ)).inv one_ne_zero).smul_const z.2
  norm_num at hq hv
  exact hq.prodMk hv

theorem time_deriv (s t : ℝ) :
    HasDerivAt (fun r ↦ oldTime s r t) (-3*(t-s)) 1 := by
  have hh := ((hasDerivAt_const (1:ℝ) (t-s)).div
    ((hasDerivAt_id' (1:ℝ)).pow 3) (by norm_num)).const_add s
  change HasDerivAt (fun r ↦ oldTime s r t) _ 1 at hh
  convert hh using 1
  norm_num
  ring

@[expose] def response (x : ℝ → State d) (s t : ℝ) :=
  (-3*(t-s)) • (x t).2 + (2:ℝ) • (x t).1

theorem response_deriv (h : Orbit κ c x a b) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    HasDerivWithinAt (fun r ↦ (scaled s r x t).1) (response x s t) (Ici 1) 1 := by
  have hq := (ContinuousLinearMap.fst ℝ (Configuration d)
    (Configuration d)).hasFDerivAt.comp_hasDerivWithinAt t (h.follows t ht)
  have he : t = oldTime s 1 t := by simp [oldTime]
  have maps : MapsTo (fun r ↦ oldTime s r t) (Ici 1) (Icc a b) :=
    fun _ hr ↦ oldTime_maps hs hr ht
  have hp := hq.scomp_of_eq 1 (time_deriv s t).hasDerivWithinAt maps he
  have h2 : HasDerivAt (fun r : ℝ ↦ r^2) 2 1 := by
    have hr := (hasDerivAt_id' (1:ℝ)).pow 2
    norm_num at hr
    exact hr
  have hh := h2.hasDerivWithinAt.smul hp
  change HasDerivWithinAt (fun r ↦ (scaled s r x t).1)
    ((1:ℝ)^2 • ((-3*(t-s)) • (x t).2) + (2:ℝ) • (x (oldTime s 1 t)).1) _ _ at hh
  rw [one_pow,one_smul,← he] at hh
  exact hh

variable {Φ : State d → Configuration d} {D : State d →L[ℝ] Configuration d}

theorem scaled_response (h : Orbit κ c x a b) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
    (exactFlow : Endpoint κ c a b s t Φ) (der : HasFDerivAt Φ D (x s)) :
    D (initial (x s)) = response x s t := by
  have he : ∀ r ∈ Ici (1:ℝ), Φ (dilate r (x s)) = (scaled s r x t).1 := by
    intro r hr
    have eq := exactFlow _ (h.dilation hs hr)
    rwa [show scaled s r x s = dilate r (x s) by simp [scaled,oldTime]] at eq
  have h0 : dilate 1 (x s) = x s := by simp [dilate]
  have dh := (der.comp_hasDerivAt_of_eq 1 (initial_deriv (x s)) h0.symm).hasDerivWithinAt
    (s := Ici 1)
  have dr := (response_deriv h hs ht).congr he (he _ le_rfl)
  exact (dh.derivWithin (uniqueDiffWithinAt_Ici _)).symm.trans
    (dr.derivWithin (uniqueDiffWithinAt_Ici _))

end SJSUShear
end
