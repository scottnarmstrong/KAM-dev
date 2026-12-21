/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SJSUFull.Ten.Evidence
public import SJSUFull.Replay.NodeProof
public import SJSUFull.Long.Observed
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! The inverse and element calculations use the original integer grids. -/

public section
noncomputable section
namespace SJSUReplay.Ten
open SJSUAnalysis SJSUAnalysis.Orbital SJSUAnalysis.PlanarModel
open SJSUPacked (readCorner)

theorem observed_pass {z : Point} {i : Body} {y : Reading} (h : observation z i y = true) :
    SJSUPacked.Observed (SJSULong.Observed.windows i) z i y.read := by
  simp only [observation,Bool.and_eq_true,decide_eq_true_eq,inGrid] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hR,hV⟩,hw⟩,ha⟩,he⟩,hr⟩,hg⟩,hc⟩,h1⟩,h2⟩ := h
  refine ⟨hR,hV,hw,ha,he,small_pass hr,small_pass hg,small_pass hc,?_,?_⟩
  · fin_cases i <;> exact h1
  · fin_cases i <;> exact h2

theorem control {v : SJSUReplay.Vertex} (h : vertex v = true) :
    Controlled (readCorner v.read) 6 111000000 := by
  simp only [vertex,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hf,hp⟩,hi⟩,_⟩ := h
  have p : 0 ≤ (v.p:ℝ)/2^32 := by positivity
  have b : (v.b:ℝ)/2^96 ≤ 6 := by
    rw [div_le_iff₀ (by positivity)]
    exact_mod_cast hf
  have c : (v.p:ℝ)/2^32 ≤ 110000000 := by
    rw [div_le_iff₀ (by positivity)]
    exact_mod_cast hp
  have it : InvertibleTest ((v.p:ℝ)/2^32) (1/2^12) (18/2^60) 111000000 := by
    refine ⟨p,?_,?_⟩ <;> linarith only [c]
  have ok := ((invertible_pass hi).rounded (u := v.read)).controlled it
    (by positivity) (by norm_num)
  exact ⟨by norm_num,ok.C_nonneg,
    fun w => (ok.bound w).trans (mul_le_mul_of_nonneg_right b (norm_nonneg w)),ok.solve⟩

@[expose] def values (a : Series) (i : Nat) := readCorner (a.node i).read

theorem Ready.readings {a : Series} {n : Nat} {rev : Bool} (h : Ready a rev n) :
    VertexReadings (l^2) c SJSULong.Observed.windows n (values a) := by
  apply SJSUPacked.Observed.readings (u := fun i => (a.node i).read)
  intro j hj i
  have ok := h.good j hj
  rw [vertex,Bool.and_eq_true] at ok
  exact ⟨_,observed_pass (all3_true ok.2 i)⟩

end SJSUReplay.Ten
end
