/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.LongQuadratic.Evidence
public import SJSUFull.LongQuadratic.Windows
public import SJSUFull.Quadratic.Stable
public import SJSUFull.Giga.Stability
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
Physical stability from two second-order calculations. The observations
and distance tests are those of the first-order calculation. All bounds
on the second variation refer to the same polynomials and joins.
-/

public section
noncomputable section
namespace SJSUQuadratic.Long
open SJSUAnalysis SJSUAnalysis.PlanarModel SJSUAnalysis.PlanarRecords
open SJSUAnalysis.Orbital SJSUReplay SJSUPacked
open Set Design

variable {b : Extension} {a : Series} {d : Design} {rev : Bool} {n : ℕ} {x₀ z : Phase}

namespace Extension.Checked
variable (h : b.Checked a d rev n) (g : d.Fits)
include h g

theorem entry (hs : ‖z-readPoint (SJSUReplay.initial rev) 160‖ ≤ 1/2^160)
    (hx : ‖x₀-z‖ ≤ d.ρ) : (b.chart a 0).Inside x₀ (d.radius 0) := by
  have hc := h.control g (Nat.zero_le _)
  rw [atZero]
  refine hc.start g.positive (hc.basis.start ?_) ?_ g.initial
  · have eq : (b.chart a 0).center = readPoint (SJSUReplay.initial rev) 160 := by
      change readPoint (a.node 0).z 160 = _
      rw [h.ready.start]
    rw [eq]
    exact mul_le_mul_of_nonneg_left
      ((norm_sub_le_norm_sub_add_norm_sub x₀ z _).trans (add_le_add hx hs)) g.bound
  have hh := g.bend
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left g.ordered (by positivity : 0 ≤ 2*d.H)) g.bound) g.contraction

theorem orbit (hp : 0 < n) (hn : n ≤ d.plan.ticks)
    (hx : (b.chart a 0).Inside x₀ (d.radius 0)) :
    Stable (l^2) c x₀ 0 (years n) bands := by
  obtain ⟨x,ini,dx,uniq,vertex,pos⟩ := (h.steps g hn).confinement hx
  have apart (t : ℝ) (ht : t ∈ Icc 0 (years n)) : Apart (x t).1 2 1 := by
    obtain ⟨i,k,u,hu,rfl⟩ := locate hp ht
    have hg := ((h.polynomial k).basic.distance u hu).apart (by decide)
    exact hg.of_near ((pos i k u hu).trans g.position)
  have path := motion_of_apart PlanarModel.solar.physical dx apart
  have atNodes (i : ℕ) (hi : i ≤ n) :
      Orbital.Bounded (l^2) c SJSULong.Observed.vertices (x (years i)) :=
    atVertex h.ready.readings PlanarModel.solar.physical hi
      ((vertex i hi).trans (g.vertex (hi.trans hn)))
  have all := path.positiveTime hp (PlanarModel.solar.sufficient SJSULong.Observed.marginsFit)
    atNodes
  exact ⟨x,ini,dx,uniq,fun t ht ↦
    ⟨apart t ht, all t ht, (all t ht).radii finalAllowed PlanarModel.solar.physical (apart t ht)⟩⟩

end Extension.Checked

theorem Design.Fits.stability (g : d.Fits) {e : Extension} {f : Series}
    (p : b.Checked a d false n) (q : e.Checked f d true n)
    (hp : 0 < n) (hn : n ≤ d.plan.ticks) (hx : ‖x₀-PlanarModel.center‖ ≤ d.ρ) :
    Stable (l^2) c x₀ (-(years n)) (years n) bands := by
  have u := p.orbit g hp hn (p.entry g (by
    rw [show SJSUReplay.initial false = Epoch.beginning.z from epoch_eq,Epoch.initialState]
    exact SJSUAnalysis.PlanarModel.initial) hx)
  have hy : ‖flip x₀ - flip PlanarModel.center‖ ≤ d.ρ := by rw [flip_dist]; exact hx
  have v := q.orbit g hp hn (q.entry g (by
    rw [initial_eq,reverse_read,Epoch.initialState,flip_dist]
    exact SJSUAnalysis.PlanarModel.initial) hy)
  exact twoPasses (years_nonneg _) u v

end SJSUQuadratic.Long
end
