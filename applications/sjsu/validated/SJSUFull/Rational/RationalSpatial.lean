/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Rational.RationalInputs
public import SJSUFull.Analysis.SpatialBands
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-! Specialization to the two lists of literal spatial block records. -/
public section
noncomputable section
namespace SJSURational.Spatial
open SJSUAnalysis SJSUAnalysis.Orbital SJSUAnalysis.SpatialModel
open SJSUAnalysis.SpatialRecords SpatialSummary

@[expose] def Captured (rows : List Row) (s : Summary) (z : Point 3) (τ : Trace 3) :=
  TraceTests fmt rows readings 4000000 s.peakStart 11000000 (1/2^160) (1/2^96)
    limits primary coeff z τ

@[expose] def Test : Prop :=
  ∃ τ τ' : Trace 3, Captured forwardRows forwardSummary epoch τ ∧
    Captured backwardRows backwardSummary (reversePoint epoch) τ'

theorem captured {x : State 3} {z : Point 3} {τ : Trace 3} {rows : List Row}
    {s : Summary} (h : Captured rows s z τ) (hx : ‖x - readPoint z‖ ≤ 1/2^160) :
    Evidence rows s (l^2) (ratios coeff) x (seen τ) ∧
      VertexReadings (l^2) c readings 4000000 (seen τ) := by
  unfold Captured at h
  have hp := h.evidence close (x := x) (L := 12000000) (by simpa using hx)
    (by norm_num) (by norm_num) (by decide) (by norm_num)
  rw [tolerance] at hp
  refine ⟨⟨paths τ,bNorm τ,cNorm τ,?_⟩,h.readings close gravitation (by norm_num [limits])⟩
  norm_num [frameUnit] at hp ⊢
  exact hp

theorem stability (test : Test) {x₀ : State 3} (hx : ‖x₀-center‖ ≤ 5/10^22) :
    Stable (l^2) c x₀ (-1000000) 1000000 bands := by
  obtain ⟨τ,τ',hp,hn⟩ := test
  obtain ⟨ep,vp⟩ := captured hp accurate
  obtain ⟨en,vn⟩ := captured (x := flip center) hn (by rw [reverse_read,flip_dist]; exact accurate)
  have gr := gravitation
  rw [tolerance] at gr
  exact SpatialRecords.stability solar gr ep en vp vn hx

end SJSURational.Spatial
end
