/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Analysis.ForceContinuous
public import SJSUFull.Analysis.Jacobian
public import SJSUFull.Analysis.Rounded

/-!
Interface to the unaveraged equations. The hypotheses give local information
on approximate paths and on vertex matrices. All norms are sup norms.
-/
public section
noncomputable section
namespace SJSUAnalysis
open Set
variable {d N : ℕ} {κ : ℝ} {c : Fin 3 → ℝ} {M B C ε D Q U V R ρ u p e f : ℝ}

/-- The two approximate polynomials and the velocities and accelerations they supply. -/
structure PathData (d : ℕ) where
  center : ℝ → State d
  accel : ℝ → Configuration d
  frame : ℝ → State d →L[ℝ] State d
  frameAccel : ℝ → State d → Configuration d

@[expose] def PathData.jet (κ : ℝ) (c : Fin 3 → ℝ) (j : PathData d) : Jet (Configuration d) :=
  ⟨j.center, j.accel, fun t ↦ tangent κ c (j.center t).1, j.frame, j.frameAccel⟩

/-- Conditions inside a step. Only the nominal data are evaluated.
The exact force and exact directional derivative are explicit functions. -/
structure Residuals (κ : ℝ) (c : Fin 3 → ℝ) (j : PathData d) (ε D : ℝ) : Prop where
  centerDeriv : ∀ t ∈ window, HasDerivWithinAt j.center ((j.center t).2, j.accel t) window t
  accelCont : ContinuousOn j.accel window
  frameDeriv : ∀ t ∈ window, ∀ w,
    HasDerivWithinAt (fun s ↦ j.frame s w) ((j.frame t w).2, j.frameAccel t w) window t
  distance : ∀ t ∈ window, Distances (j.center t).1
  state : ∀ t ∈ window, ‖newton κ c (j.center t).1 - j.accel t‖ ≤ ε
  variation : ∀ t ∈ window, ∀ w,
    ‖newtonJac κ c (j.center t).1 (j.frame t w).1 - j.frameAccel t w‖ ≤ D * ‖w‖

variable {v v' : ℕ → Vertex (Configuration d)} {j j' : ℕ → PathData d}
variable {z x₀ : State d}

/-- Conditions for one direction of time. A rounded approximate inverse
is required at every vertex, including the last. -/
structure Checked (κ : ℝ) (c : Fin 3 → ℝ) (z : State d) (N : ℕ)
    (v : ℕ → Vertex (Configuration d)) (j : ℕ → PathData d)
    (B p e f ε D U V u : ℝ) : Prop where
  vertices : ∀ i, i ≤ N → RoundedFrame (v i) B p e f
  steps : ∀ i, i < N → Residuals κ c (j i) ε D
  joins : ∀ i, i < N → Joins ((j i).jet κ c) (v i) (v (i+1)) U V
  initial : ‖z - (v 0).center‖ ≤ u

theorem Residuals.valid {k : PathData d} (a : Residuals κ c k ε D) (reg : Regime d κ c Q)
    (hε : 0 ≤ ε) (small : ε ≤ 1/1000) (hD : 0 ≤ D) (hQ : 0 ≤ Q) (hB : 0 ≤ B)
    (hb : ∀ w, ‖k.frame 0 w‖ ≤ B * ‖w‖) : Valid (k.jet κ c) (newton κ c) ε D Q B := by
  have hc : ContinuousOn k.center window := fun t ht ↦
    (a.centerDeriv t ht).continuousWithinAt
  exact {
    ε_nonneg := hε
    ε_small := small
    D_nonneg := hD
    Q_nonneg := hQ
    B_nonneg := hB
    centerDeriv := a.centerDeriv
    accelCont := a.accelCont
    forceCont := Distances.continuous reg.dim κ c hc.fst a.distance
    forceLip := fun t ht _ hu _ hv ↦ reg.forceLip (a.distance t ht) hu hv
    residual := a.state
    operator := fun t ht ↦ reg.operator (a.distance t ht)
    expansion := fun t ht _ hu ↦ reg.expansion (a.distance t ht) hu
    frameDeriv := a.frameDeriv
    variation := a.variation
    frameInitial := hb }

namespace Checked
variable (h : Checked κ c z N v j B p e f ε D U V u)
include h

theorem inputs (reg : Regime d κ c Q) (test : InvertibleTest p e f C)
    (hs : Comparison N M B C ε D Q U V R) (small : ε ≤ 1/1000) :
    Inputs (newton κ c) z N v (fun i ↦ (j i).jet κ c) B C ε D Q U V u := by
  refine ⟨fun i hi ↦ (h.vertices i hi).controlled test hs.B0 hs.C0, ?_, h.joins, h.initial⟩
  intro i hi
  have hb := (h.vertices i hi.le).bound
  rw [(h.joins i hi).initial] at hb
  exact (h.steps i hi).valid reg hs.ε0 small hs.D0 hs.Q0 hs.B0 hb

theorem separation (hd : d ≤ 3) : ∀ i, i < N → ∀ t ∈ window,
    Apart ((((j i).jet κ c).center t).1) (21/10) (11/10) :=
  fun i hi t ht ↦ ((h.steps i hi).distance t ht).apart hd
end Checked

/-- No orbit, force regularity estimates, exact frame inverses or time-dependent
error recurrence are required as input. The polynomial and matrix checks
at the specified data remain to be supplied. -/
theorem Parameters.checked (h : Parameters N M B C ε D Q U V R ρ u)
    (hN : 0 < N) (reg : Regime d κ c Q) (test : InvertibleTest p e f C)
    (small : ε ≤ 1/1000)
    (hp : Checked κ c z N v j B p e f ε D U V u)
    (hm : Checked κ c (flip z) N v' j' B p e f ε D U V u)
    (hx : ‖x₀-z‖ ≤ ρ) :
    ∃ x, x 0 = x₀ ∧ Follows (newton κ c) x (-(years N)) (years N) ∧
      (∀ y, y 0 = x₀ → Follows (newton κ c) y (-(years N)) (years N) →
        EqOn x y (Icc (-(years N)) (years N))) ∧
      (∀ t ∈ Icc (-(years N)) (years N), Apart (x t).1 2 1) ∧
      ∀ i, i ≤ N → ‖x (years i) - (v i).center‖ ≤ 1/10^12 ∧
        ‖x (-(years i)) - flip (v' i).center‖ ≤ 1/10^12 :=
  h.newtonian hN (hp.inputs reg test h.toComparison small)
    (hm.inputs reg test h.toComparison small) (hp.separation reg.dim) (hm.separation reg.dim) hx

end SJSUAnalysis
end
