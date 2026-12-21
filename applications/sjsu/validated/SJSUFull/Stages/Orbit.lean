/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Stages.Chain
public import SJSUFull.Tensor.Evidence

/-!
Enclosures by successive scalar comparisons. The trajectory is checked
once, and the same schedules apply to every shorter two-sided prefix.
-/

public section
noncomputable section
namespace SJSUQuadratic.Stages
open SJSUAnalysis SJSUAnalysis.PlanarModel SJSUAnalysis.PlanarRecords
open SJSUAnalysis.PlanarBridge SJSUAnalysis.Canonical SJSUAnalysis.Orbital
open SJSUReplay SJSUPacked Long Long.Design Set

variable {b : Extension} {a : Series} {d : Design} {rev : Bool}
variable {n m k : ℕ} {s t x : ℝ} {r R : ℕ → ℝ} {x₀ : Phase}

theorem orbit (h : b.Checked a d rev n) (g : (part d k s x).Fits)
    (w : Schedule d m s t r R) (hp : 0 < n) (hn : n ≤ m)
    (hx : (b.chart a 0).Inside x₀ (r 0)) :
    Stable (l^2) c x₀ 0 (years n) bands := by
  obtain ⟨y,ini,dy,uniq,vertex,pos⟩ := (steps h g w hn).confinement hx
  have apart (u : ℝ) (hu : u ∈ Icc 0 (years n)) : Apart (y u).1 2 1 := by
    obtain ⟨i,l₀,z,hz,rfl⟩ := locate hp hu
    have hg := ((h.polynomial l₀).basic.distance z hz).apart (by decide)
    exact hg.of_near ((pos i l₀ z hz).trans (w.position i (l₀.trans_le hn)))
  have path := motion_of_apart PlanarModel.solar.physical dy apart
  have atNodes (i : ℕ) (hi : i ≤ n) :
      Orbital.Bounded (l^2) c SJSULong.Observed.vertices (y (years i)) :=
    Long.atVertex h.ready.readings PlanarModel.solar.physical hi
      ((vertex i hi).trans (w.vertex i (hi.trans hn)))
  have all := path.positiveTime hp (PlanarModel.solar.sufficient SJSULong.Observed.marginsFit)
    atNodes
  exact ⟨y,ini,dy,uniq,fun u hu ↦
    ⟨apart u hu, all u hu, (all u hu).radii finalAllowed PlanarModel.solar.physical (apart u hu)⟩⟩

theorem stability (h : Evidence d n) (g : (part d k s x).Fits) (w : Covers d m s t)
    (hp : 0 < n) (hn : n ≤ m) (hx : ‖x₀-PlanarModel.center‖ ≤ d.ρ) :
    Stable (l^2) c x₀ (-(years n)) (years n) bands := by
  obtain ⟨_,_,_,_,p,q⟩ := h
  obtain ⟨_,_,schedule⟩ := w
  have u := orbit p g schedule hp hn (entry p g schedule (by
    rw [show SJSUReplay.initial false = Epoch.beginning.z from epoch_eq,Epoch.initialState]
    exact SJSUAnalysis.PlanarModel.initial) hx)
  have hy : ‖flip x₀ - flip PlanarModel.center‖ ≤ d.ρ := by rw [flip_dist]; exact hx
  have v := orbit q g schedule hp hn (entry q g schedule (by
    rw [initial_eq,reverse_read,Epoch.initialState,flip_dist]
    exact SJSUAnalysis.PlanarModel.initial) hy)
  exact twoPasses (years_nonneg _) u v

theorem region {p : Tensor.Limits} (h : Tensor.Both p n) (a : Tensor.Compatible p d)
    (g : (part d k s x).Fits) (w : Covers d m s t) (hp : 0 < n) (hn : n ≤ m) :
    SJSUFeed.Region n d.ρ := by
  intro z hx
  have ht : 0 < years n := by unfold years; positivity
  exact reconstruct scaling planarClearances (transfer scaling
    ((neg_lt_zero.mpr ht).trans ht) ⟨neg_nonpos.mpr ht.le,ht.le⟩
    (stability (h.evidence a) g w hp hn hx))

end SJSUQuadratic.Stages
end
