/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Replay.PrefixWeight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! A checked prefix carries the physical radius of the full weighted argument. -/

public section
noncomputable section
namespace SJSUReplay.Method
open SJSUPacked SJSUAnalysis SJSUAnalysis.PlanarModel SJSUAnalysis.PlanarRecords
open SJSUAnalysis.Orbital
variable {α : Type} {mth : Method α} {x y : α} {n : Nat} {rev : Bool}

theorem Prefix.measured (h : mth.Prefix rev n x) (hn : n ≤ 4000000) {z : Phase}
    (hi : ‖z-readPoint (mth.view x).z 160‖ ≤ 1/2^160) :
    let a := (mth.series x).trace
    MeasuredPass (l^2) m z n (seen a) (fun i => path (a.step i)) planarTolerance
      (bNorm a.frameCap) (cNorm a.inverseCap) 12000000 (2/10^32) (2/10^16) 1
      (24/2^96) (start (summary rev)) (1/10^21) (1/2^160) (recordZ (summary rev).weighted) := by
  refine ⟨⟨fun i _ => left_nonneg _ i,fun i _ => right_nonneg _ i,?_,?_,h.weight hn⟩,
    costs hn rev,?_,?_,fun i hi => (h.intervals i hi).valid,
    fun i hi => (h.intervals i hi).joins.joins _ _,hi⟩
  · intro i hi
    rw [bNorm,div_le_iff₀ (by positivity)]
    change (((mth.series x).node i).b : ℝ) ≤ _
    exact_mod_cast (h.nodes i hi).frame
  · intro i hi
    exact (monotoneC (h.nodes i hi).inverse).trans (by norm_num [recordC])
  · have hh := h.first
    simp only [starts,Bool.and_eq_true,decide_eq_true_eq] at hh
    exact mul_le_mul_of_nonneg_right (monotoneC hh.1.2) (by positivity)
  intro i hi
  have v := h.nodes i hi
  refine ⟨(((mth.series x).node i).p:ℝ)/2^32,by positivity,?_,?_,v.check.rounded⟩
  · have hp : (((mth.series x).node i).p:ℝ) ≤ 11000000*2^32 := by exact_mod_cast v.inverse
    linarith
  rw [cNorm,recordC,mul_div_assoc]
  rfl

theorem weighted_stability (hpos : 0 < n) (hn : n ≤ 4000000)
    (h : mth.Prefix false n x) (g : mth.Prefix true n y)
    {x₀ : Phase} (hx : ‖x₀-center‖ ≤ 1/10^21) :
    Stable (l^2) c x₀ (-(years n)) (years n) bands := by
  have p := h.measured hn (z := center) (by
    rw [h.entry,show initial false = Epoch.beginning.z from epoch_eq,Epoch.initialState]
    exact SJSUAnalysis.PlanarModel.initial)
  have q := g.measured hn (z := flip center) (by
    rw [g.entry,initial_eq,reverse_read,Epoch.initialState,flip_dist]
    exact SJSUAnalysis.PlanarModel.initial)
  have all := p.both q hpos planarAdmissible masses
    (planarRegime masses.gravity masses.exact) (by norm_num) hx
  exact stable all hpos PlanarModel.solar.physical (PlanarModel.solar.sufficient adequate)
    finalAllowed (h.observations.nodes (by decide) PlanarModel.solar.physical bandsFit)
    (g.observations.nodes (by decide) PlanarModel.solar.physical bandsFit)

end SJSUReplay.Method
end
