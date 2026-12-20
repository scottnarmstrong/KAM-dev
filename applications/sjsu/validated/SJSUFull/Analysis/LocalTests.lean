/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Analysis.RadialJacobian
public import SJSUFull.Analysis.Mass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
The inputs use only addition, subtraction, multiplication, differentiation
and uniform inequalities for the approximate paths. They can in particular
be supplied by polynomial identities and coefficient bounds.
-/
public section
noncomputable section
namespace SJSUAnalysis
open Set Edge Radial

structure Tolerances where
  mass : ℝ
  initial : ℝ
  differential : ℝ
  square : ℝ
  jacobian : ℝ
  center : ℝ
  frame : ℝ
  position : ℝ

namespace Tolerances
@[expose] def radial (a : Tolerances) := estimate a.initial a.differential a.square
@[expose] def variation (a : Tolerances) := a.jacobian/4+7/2*a.radial
@[expose] def stateError (a : Tolerances) := 50*a.mass+80*a.radial+a.center
@[expose] def frameError (a : Tolerances) :=
  (126*a.mass+2*a.variation)*a.position + a.frame
end Tolerances

structure Admissible (a : Tolerances) (ε D : ℝ) : Prop where
  mass : 0 ≤ a.mass
  square : a.square ≤ 1/1000
  jacobian : 0 ≤ a.jacobian
  radial : 0 ≤ a.radial
  state : a.stateError ≤ ε
  variation : a.frameError ≤ D

structure MassTest (κ : ℝ) (c m : Fin 3 → ℝ) (a : Tolerances) : Prop where
  gm : κ ∈ Icc (39:ℝ) 40
  exact : ∀ i, c i ∈ Icc (0:ℝ) (1/1000)
  approx : ∀ i, m i ∈ Icc (0:ℝ) (1/1000)
  close : ∀ i, |c i - m i| ≤ a.mass

structure EdgeData (d : ℕ) where
  radial : Functions
  jacobian : ℝ → Vec d → Vec d

/-- S J u = W (S u - 3 (x·u) x), up to a residual.
Here the S in this identity is the exact sum of squares. -/
structure EdgeTest {d : ℕ} (κ : ℝ) (a : Tolerances) (L : ℝ)
    (x : ℝ → Vec d) (p : EdgeData d) : Prop where
  radial : Tests κ x p.radial L a.initial a.differential a.square
  jacobian : ∀ t ∈ window, ∀ u,
    ‖sqLen (x t) • p.jacobian t u - p.radial.W t • M (x t) u‖ ≤ a.jacobian*‖u‖

structure EdgeFamily (d : ℕ) where
  star : Fin 3 → EdgeData d
  pair : Fin 3 → Fin 3 → EdgeData d

variable {d : ℕ} {a : Tolerances} {κ ε D : ℝ} {c m : Fin 3 → ℝ}
variable {p : EdgeFamily d} {j : PathData d}

@[expose] def nominal (j : PathData d) (t : ℝ) := (j.center t).1
@[expose] def relative (j : PathData d) (i k : Fin 3) (t : ℝ) :=
  nominal j t i - nominal j t k

@[expose] def approximateForce (p : EdgeFamily d) (m : Fin 3 → ℝ) (j : PathData d) (t : ℝ) :=
  assemble m (fun i ↦ (p.star i).radial.W t • nominal j t i)
    (fun i k ↦ (p.pair i k).radial.W t • relative j i k t)

@[expose] def approximateTangent (p : EdgeFamily d) (m : Fin 3 → ℝ)
    (t : ℝ) (u : Configuration d) :=
  assemble m (fun i ↦ (p.star i).jacobian t (u i))
    (fun i k ↦ (p.pair i k).jacobian t (u i-u k))

/-- The diagonal of the pair table is never used. The two orientations of
a pair can use the same S, W and J. -/
structure EdgeTests (κ : ℝ) (a : Tolerances) (p : EdgeFamily d) (j : PathData d) : Prop where
  solar : ∀ i, EdgeTest κ a (121/6) (fun t ↦ nominal j t i) (p.star i)
  pair : ∀ i k, i ≠ k → EdgeTest κ a 5 (relative j i k) (p.pair i k)

namespace EdgeTests
variable (h : EdgeTests κ a p j) (ha : Admissible a ε D)
include h ha

theorem distance {t : ℝ} (ht : t ∈ window) : Distances (nominal j t) := by
  constructor
  · intro i
    exact le_trans (by linarith only [ha.square]) ((h.solar i).radial.lower ht)
  · intro i k hn
    exact le_trans (by linarith only [ha.square]) ((h.pair i k hn).radial.lower ht)

theorem force (hm : MassTest κ c m a) {t : ℝ} (ht : t ∈ window) :
    ‖newton κ c (nominal j t) - approximateForce p m j t‖ ≤
      50*a.mass + 80*a.radial := by
  have hd := h.distance ha ht
  rw [newton_def,approximateForce]
  refine le_trans (assemblyError (a := 10) (b := 10) (e := a.radial*40)
    (r := a.radial*40) hm.close hm.approx ?_ ?_ ?_ ?_) ?_
  · intro i
    exact gravity_bound hm.gm (le_trans (by norm_num) (hd.solar i))
  · intro i k ne
    exact gravity_bound hm.gm (le_trans (by norm_num) (hd.pair i k ne))
  · intro i
    exact (h.solar i).radial.force hm.gm (by norm_num) ha.square ht
  · intro i k ne
    exact (h.pair i k ne).radial.force hm.gm le_rfl ha.square ht
  · linarith only [ha.radial]

end EdgeTests
end SJSUAnalysis
end
