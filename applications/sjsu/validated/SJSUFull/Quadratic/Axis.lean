/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Quadratic.Eccentricity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
Enlarging the axis interval on a vertex. The original observation
premises are sufficient, even when the vertex error is as large as 10⁻⁷.
-/

public section
noncomputable section
namespace SJSUQuadratic.Orbits
open SJSUAnalysis SJSUAnalysis.Orbital SJSUAnalysis.Edge SJSUAnalysis.PlanarRecords
variable {x q y v : Vec 2} {γ : ℝ} {b : Band}
namespace Close
variable (h : Close q v x y) (hg : 39 ≤ γ)
include h hg

theorem alpha_change : |alpha γ x y - alpha γ q v| ≤ 2*tol := by
  have he : alpha γ x y - alpha γ q v =
      2*(1/len x-1/len q) - (sqLen y/γ-sqLen v/γ) := by unfold alpha; ring
  rw [he]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  linarith only [h.radius,h.speed_div hg,tol_pos]

theorem within (hu : b.hi ≤ 20) (hs : Within b γ q v) : Within (enlarge b) γ x y := by
  have ha := hs.pos
  have he := h.alpha_change hg
  have h₀ : 1/20 ≤ alpha γ q v := by
    have hh := hs.axis.2.trans hu
    rw [axis,div_le_iff₀ ha] at hh
    linarith only [hh]
  have h₁ : 1/21 ≤ alpha γ x y := by
    have h₂ := (abs_le.mp he).1
    unfold tol at h₂
    linarith only [h₀,h₂]
  have hx : 0 < alpha γ x y := lt_of_lt_of_le (by norm_num) h₁
  have hdiff : |axis γ x y-axis γ q v| ≤ 1/10000 := by
    have ee : axis γ x y-axis γ q v =
        (alpha γ q v-alpha γ x y)/(alpha γ x y*alpha γ q v) := by
      unfold axis
      field_simp
    rw [ee,abs_div,abs_of_pos (mul_pos hx ha),abs_sub_comm,div_le_iff₀ (mul_pos hx ha)]
    have hh := mul_le_mul h₁ h₀ (by norm_num) hx.le
    unfold tol at he
    linarith only [he,hh]
  have hα := abs_le.mp hdiff
  have hβ := abs_le.mp (h.eccentricity hg)
  refine ⟨hx,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> dsimp only [enlarge]
  · linarith only [hs.axis.1,hα.1]
  · linarith only [hs.axis.2,hα.2]
  · linarith only [hs.ecc.1,hβ.1]
  · linarith only [hs.ecc.2,hβ.2]

end Close

theorem atVertex {κ : ℝ} {c : Fin 3 → ℝ} {N : ℕ}
    {vertices : ℕ → Vertex (Configuration 2)} {i : ℕ} {z : State 2}
    (h : VertexReadings κ c readings N vertices) (hp : Physical κ c)
    (hi : i ≤ N) (hz : ‖z-(vertices i).center‖ ≤ tol) :
    Orbital.Bounded κ c enlarged z := by
  intro k
  obtain ⟨η,ψ,hobs,ha,he⟩ := h i hi k
  have hs := h.nodes (by decide) hp bandsFit i hi (vertices i).center (by
    rw [sub_self,norm_zero]; norm_num)
  have hc := close_of_obs (x := z.1 k) (y := z.2 k) hobs
    ((norm_le_pi_norm (z-(vertices i).center).1 k).trans ((fstNorm _).trans hz))
    ((norm_le_pi_norm (z-(vertices i).center).2 k).trans ((sndNorm _).trans hz))
  exact hc.within (hp.planet k).1 (upper k) (hs k)

end SJSUQuadratic.Orbits
end
