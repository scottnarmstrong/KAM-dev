/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Analysis.Applications
public import SJSUFull.Analysis.Weighted
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
Applying the aggregate comparison directly to the Newtonian trajectory.
There is no uniform comparison assumption at this larger starting radius.
-/
public section
noncomputable section
namespace SJSUAnalysis
open Set

variable {d N : ℕ} {a : Tolerances} {κ L ε D Q V R ρ u Z : ℝ} {c m : Fin 3 → ℝ}
variable {v : ℕ → Vertex (Configuration d)} {j : ℕ → PathData d}
variable {z x₀ : State d} {B C : ℕ → ℝ}

structure MeasuredPass (κ : ℝ) (m : Fin 3 → ℝ) (z : State d) (N : ℕ)
    (v : ℕ → Vertex (Configuration d)) (j : ℕ → PathData d) (a : Tolerances)
    (B C : ℕ → ℝ) (L ε D Q V R ρ u Z : ℝ) : Prop where
  measured : Measurement B C N L Z
  cost : Costs N L ε D Q (2*u) V R Z
  start : C 0 * (ρ+u) ≤ R
  vertices : ∀ i, i ≤ N → ∃ p, 0 ≤ p ∧ p ≤ 11000000000 ∧ C i = 1001/1000*p ∧
    RoundedFrame (v i) (B i) p (1/2^12) (18/2^60)
  steps : ∀ i, i < N → ∃ b, PathTests κ m a b (j i)
  joins : ∀ i, i < N → Joins ((j i).jet κ m) (v i) (v (i+1)) (2*u) V
  initial : ‖z - (v 0).center‖ ≤ u

@[expose] def measuredRadius (B C : ℕ → ℝ) (ε D Q u V R : ℝ) :=
  majorant (increments B C ε D Q (2*u) V R) R

namespace MeasuredPass
variable (h : MeasuredPass κ m z N v j a B C L ε D Q V R ρ u Z)
include h

theorem control {i : ℕ} (hi : i ≤ N) : Controlled (v i) (B i) (C i) := by
  obtain ⟨p,hp,pmax,eq,hf⟩ := h.vertices _ hi
  rw [eq]
  exact hf.controlled (weightedTest hp pmax) (h.measured.B0 _ hi)
    (mul_nonneg (by norm_num) hp)

theorem inside (hx : ‖x₀-z‖ ≤ ρ) : Inside (v 0) x₀ (measuredRadius B C ε D Q u V R 0) := by
  rw [measuredRadius,(h.cost.accumulation h.measured).initial]
  apply (h.control (Nat.zero_le _)).start
  have hp := (norm_sub_le_norm_sub_add_norm_sub x₀ z (v 0).center).trans (add_le_add hx h.initial)
  exact (mul_le_mul_of_nonneg_left hp (h.measured.C0 0 (Nat.zero_le _))).trans h.start

theorem chain (ha : Admissible a ε D) (hm : MassTest κ c m a)
    (reg : Regime d κ c Q) (hε : ε ≤ 1/1000) :
    Chain (newton κ c) N v (fun i ↦ (j i).jet κ c) B C (measuredRadius B C ε D Q u V R)
      ε D Q (2*u) V := by
  refine ⟨fun i hi ↦ h.control hi, ?_, ?_, ?_, fun _ hi ↦ h.cost.scalar h.measured hi⟩
  · intro i hi
    obtain ⟨b,hb⟩ := h.steps i hi
    have hf := (h.control hi.le).bound
    rw [(h.joins i hi).initial] at hf
    exact (hb.residuals ha hm reg.dim).valid reg h.cost.ε0 hε h.cost.D0 h.cost.Q0
      (h.measured.B0 i hi.le) hf
  · intro i hi
    have hh := h.joins i hi
    exact ⟨hh.start,hh.initial,hh.center,hh.frame,hh.V_nonneg⟩
  · intro i hi
    exact (h.cost.vertex h.measured hi.le).trans (by norm_num)

theorem apart (hN : 0 < N) (ha : Admissible a ε D) (hm : MassTest κ c m a)
    (reg : Regime d κ c Q) (hε : ε ≤ 1/1000) (hx : ‖x₀-z‖ ≤ ρ)
    {x : ℝ → State d} (ini : x 0 = x₀) (dx : Follows (newton κ c) x 0 (years N)) :
    ∀ t ∈ Icc 0 (years N), Apart (x t).1 2 1 := by
  obtain ⟨p,_,_,uniq,_,pos⟩ := (h.chain ha hm reg hε).confinement (h.inside hx)
  intro t ht
  rw [← uniq _ ini dx ht]
  obtain ⟨i,k,s,hs,rfl⟩ := locate hN ht
  obtain ⟨_,hb⟩ := h.steps i k
  apply (((hb.edges.distance ha hs).apart reg.dim)).of_near
  apply le_trans (pos i k s hs)
  dsimp only [ell,measuredRadius]
  linarith only [h.cost.vertex h.measured k.le,hε]

theorem forward (hN : 0 < N) (ha : Admissible a ε D) (hm : MassTest κ c m a)
    (reg : Regime d κ c Q) (hε : ε ≤ 1/1000) (hx : ‖x₀-z‖ ≤ ρ) :
    ForwardEnclosed κ c x₀ (years N) N v := by
  obtain ⟨x,ini,dx,hu,hv,_⟩ := (h.chain ha hm reg hε).confinement (h.inside hx)
  exact ⟨x,ini,dx,hu,h.apart hN ha hm reg hε hx ini dx,
    fun i k ↦ (hv i k).trans (h.cost.vertex h.measured k)⟩

end MeasuredPass
end SJSUAnalysis
end
