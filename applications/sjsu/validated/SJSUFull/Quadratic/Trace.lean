/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Quadratic.Planar
public import SJSUFull.Quadratic.Axis

/-!
Numerical input to a one-sided calculation. These tests are on the
polynomials, matrices, radii, inverse norms and vertex observations.
-/

public section
noncomputable section
namespace SJSUQuadratic
open SJSUAnalysis SJSUAnalysis.Orbital SJSUAnalysis.PlanarRecords
open Set

structure Trace where
  v : ℕ → Chart Plane
  p : ℕ → PolynomialData
  B : ℕ → ℝ
  C : ℕ → ℝ
  H : ℕ → ℝ
  r : ℕ → ℝ
  R : ℕ → ℝ

namespace Trace

@[expose] def data (a : Trace) (κ : ℝ) (c : Fin 3 → ℝ) : Data Plane :=
  ⟨a.v,fun i ↦ (a.p i).trial κ c,a.B,a.C,a.H,a.r,a.R⟩

@[expose] def vertices (a : Trace) (i : ℕ) := (a.v i).toVertex

structure Checked (a : Trace) (κ : ℝ) (c : Fin 3 → ℝ) (N : ℕ) (ε D L U V W : ℝ) :
    Prop where
  Epos : 0 ≤ ε
  Esmall : ε ≤ 1/1000
  Dpos : 0 ≤ D
  Lpos : 0 ≤ L
  control : ∀ i, i ≤ N → (a.v i).Good (a.B i) (a.C i) (a.H i)
  polynomial : ∀ i, i < N → (a.p i).Test κ c ε D L
  meeting : ∀ i, i < N → Meeting ((a.p i).trial κ c) (a.v i) (a.v (i+1)) U V W
  allowance : ∀ i, i < N → Allowance ε D L (a.B i) (a.H i) (a.C (i+1)) (a.H (i+1))
    U V W (a.r i) (a.r (i+1)) (a.R i)
  size : ∀ i, i < N → (a.data κ c).position ε D L i ≤ 1/100
  vertex : ∀ i, i ≤ N → (a.data κ c).dev i ≤ Orbits.tol
  observe : VertexReadings κ c readings N a.vertices

/-- Linear coordinates at the epoch, followed by inversion of the chart. -/
structure Starts (a : Trace) (x₀ : Phase) (s : ℝ) : Prop where
  radius : 0 ≤ a.r 0
  projected : Inside (a.v 0).toVertex x₀ s
  factor : Chart.factor (a.C 0) (a.H 0) (a.r 0) < 1
  bound : s+a.C 0*(a.H 0*(a.r 0)^2) ≤ a.r 0

namespace Checked
variable {κ ε D L U V W s : ℝ} {a : Trace} {c : Fin 3 → ℝ} {N : ℕ} {x₀ : Phase}
variable (h : a.Checked κ c N ε D L U V W)
include h

theorem tests (reg : Regime 2 κ c 1) :
    (a.data κ c).Tests (newton κ c) N ε D L U V W :=
  ⟨h.control, fun i hi ↦ (h.polynomial i hi).good reg h.Epos h.Esmall h.Dpos h.Lpos
    (h.control i hi.le) (h.meeting i hi), h.meeting,h.allowance⟩

theorem orbit (hN : 0 < N) (solar : SolarData κ c) (hx : a.Starts x₀ s) :
    Stable κ c x₀ 0 (years N) bands := by
  have reg : Regime 2 κ c 1 := planarRegime
    ⟨(by norm_num : (0:ℝ) ≤ 39).trans solar.gravity.1,
     solar.gravity.2.trans (by norm_num)⟩
    (fun i ↦ ⟨(solar.masses i).1,(solar.masses i).2.trans (mass_max i)⟩)
  have he := (h.control 0 (Nat.zero_le _)).start hx.radius hx.projected hx.factor hx.bound
  obtain ⟨x,ini,dx,uniq,vertex,pos⟩ := (h.tests reg).confinement he
  have apart (t : ℝ) (ht : t ∈ Icc 0 (years N)) : Apart (x t).1 2 1 := by
    obtain ⟨i,k,u,hu,rfl⟩ := locate hN ht
    have hg := ((h.polynomial i k).basic.distance u hu).apart reg.dim
    exact hg.of_near ((pos i k u hu).trans (h.size i k))
  have path := motion_of_apart solar.physical dx apart
  have atNodes (i : ℕ) (hi : i ≤ N) : Orbital.Bounded κ c Orbits.enlarged (x (years i)) :=
    Orbits.atVertex h.observe solar.physical hi ((vertex i hi).trans (h.vertex i hi))
  have all := path.positiveTime hN (solar.sufficient Orbits.sufficient) atNodes
  exact ⟨x,ini,dx,uniq,fun t ht ↦
    ⟨apart t ht, all t ht, (all t ht).radii finalAllowed solar.physical (apart t ht)⟩⟩

end Checked
end Trace
end SJSUQuadratic
end
