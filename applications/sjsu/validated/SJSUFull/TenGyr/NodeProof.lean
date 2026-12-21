/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SJSUFull.TenGyr.Rules
public import SJSUFull.TenGyr.Charges
public import SJSUFull.Ten.NodeProof
import Mathlib.Tactic.NormNum

/-!
Extract the observations and inverse bound at every vertex of a supplied path.
-/

public section
noncomputable section
namespace SJSUReplay.TenGyr
open SJSUAnalysis SJSUAnalysis.Orbital SJSUAnalysis.PlanarModel
open SJSUPacked (readCorner)
open SJSUReplay.Ten (values)
open SJSUReplay.Giga (Plan)

structure Ready (plan : Plan) (a : Series) (rev : Bool) (n : Nat) : Prop where
  start : (a.node 0).z = SJSUReplay.initial rev
  good : ∀ i, i ≤ n → Giga.vertex plan (a.node i) = true
  path : ∀ i, i < n → ∃ w, interval (a.jet i) (a.node i) w = true ∧
    (w = a.node (i+1) ∨ ((i+1)%10000 = 0 ∧ nearby w (a.node (i+1)) = true))

variable {p : Plan} {C r ρ : ℝ}

theorem Fits.control (h : Fits p C r ρ) {v : SJSUReplay.Vertex} (g : Giga.vertex p v = true) :
    Controlled (readCorner v.read) 6 C := by
  simp only [Giga.vertex,Bool.and_eq_true,decide_eq_true_eq] at g
  obtain ⟨⟨⟨hf,hp⟩,hi⟩,_⟩ := g
  have b : (v.b:ℝ)/2^96 ≤ 6 := by
    rw [div_le_iff₀ (by positivity)]
    exact_mod_cast hf
  have c : (v.p:ℝ)/2^32 ≤ p.peak := by
    rw [div_le_iff₀ (by positivity)]
    exact_mod_cast hp
  have e := add_le_add_right (mul_le_mul_of_nonneg_right c
    (by norm_num : (0:ℝ) ≤ 18/2^60)) (1/2^12 : ℝ)
  have it : InvertibleTest ((v.p:ℝ)/2^32) (1/2^12) (18/2^60) C := by
    refine ⟨by positivity, e.trans_lt h.inverse.valid,?_⟩
    exact (c.trans h.inverse.bound).trans
      (mul_le_mul_of_nonneg_right (sub_le_sub_left e _) h.bound)
  have ok := ((invertible_pass hi).rounded (u := v.read)).controlled it
    (by positivity) h.bound
  exact ⟨by norm_num,ok.C_nonneg,
    fun w => (ok.bound w).trans (mul_le_mul_of_nonneg_right b (norm_nonneg w)),ok.solve⟩

theorem Ready.readings {a : Series} {n : Nat} {rev : Bool} (h : Ready p a rev n) :
    VertexReadings (l^2) c SJSULong.Observed.windows n (values a) := by
  apply SJSUPacked.Observed.readings (u := fun i => (a.node i).read)
  intro j hj i
  have ok := h.good j hj
  rw [Giga.vertex,Bool.and_eq_true] at ok
  exact ⟨_,Ten.observed_pass (all3_true ok.2 i)⟩

end SJSUReplay.TenGyr
end
