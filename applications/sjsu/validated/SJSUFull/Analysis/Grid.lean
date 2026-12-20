/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Analysis.Observation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Turning the recorded grid intervals into vertex bands. -/
public section
noncomputable section
namespace SJSUAnalysis.Orbital
open Set Edge
variable {d N : ℕ} {a b κ s t γ η ψ : ℝ} {c : Fin 3 → ℝ} {box : Fin 3 → Band}
variable {q v x y : Vec d} {vertices : ℕ → Vertex (Configuration d)}

structure Grid where
  low : ℕ
  high : ℕ

namespace Grid
@[expose] def lower (g : Grid) : ℝ := g.low / 2^48 - 1/10^8
@[expose] def upper (g : Grid) : ℝ := ((g.high : ℝ)+1) / 2^48 + 1/10^8
@[expose] def contains (g : Grid) (a : ℝ) :=
  a ∈ Icc ((g.low : ℝ)/2^48) (((g.high : ℝ)+1)/2^48)
theorem enlarge {g : Grid} (h : g.contains a) (he : |b-a| ≤ 1/10^8) :
    b ∈ Icc g.lower g.upper := by
  unfold lower upper
  constructor
  · linarith only [h.1,(abs_le.mp he).1]
  · linarith only [h.2,(abs_le.mp he).2]
end Grid

structure Reading where
  inverse : Grid
  square : Grid

structure Fits (r : Reading) (b : Band) : Prop where
  positive : 0 < r.inverse.lower
  lower : b.lo ≤ 1/r.inverse.upper
  upper : 1/r.inverse.lower ≤ b.hi
  emin : b.emin = 0 ∨ b.emin^2 ≤ r.square.lower
  emax : r.square.upper ≤ b.emax^2
  nonnegative : 0 ≤ b.emax

theorem Fits.within {r : Reading} {b : Band} (h : Fits r b) (hg : 39 ≤ γ)
    (ho : Observation γ q v η ψ) (ha : r.inverse.contains η) (he : r.square.contains ψ)
    (hn : Nearby q v x y) : Within b γ x y := by
  have u := Grid.enlarge ha ((ho.inverse_error hg hn).trans (by norm_num))
  have v := Grid.enlarge he (ho.square_error hg hn)
  have hp := h.positive.trans_le u.1
  refine ⟨hp,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · exact h.lower.trans (one_div_le_one_div_of_le hp u.2)
  · exact (one_div_le_one_div_of_le h.positive u.1).trans h.upper
  · rcases h.emin with hl|hl
    · rw [hl]; exact ecc_nonneg _ _ _
    · exact le_of_sq_le_sq (hl.trans v.1) (ecc_nonneg _ _ _)
  · exact le_of_sq_le_sq (v.2.trans h.emax) h.nonnegative

/-- Conditions solely on the stored vertices, polynomial tests and output
ranges. These bounds are on η and ψ before truncation for the log. -/
@[expose] def VertexReadings (κ : ℝ) (c : Fin 3 → ℝ) (r : Fin 3 → Reading)
    (N : ℕ) (vertices : ℕ → Vertex (Configuration d)) :=
  ∀ i, i ≤ N → ∀ k, ∃ η ψ,
    Observation (gm κ c k) ((vertices i).center.1 k) ((vertices i).center.2 k) η ψ ∧
    (r k).inverse.contains η ∧ (r k).square.contains ψ

theorem VertexReadings.nodes {r : Fin 3 → Reading} (h : VertexReadings κ c r N vertices)
    (hd : d ≤ 3) (hp : Physical κ c) (hf : ∀ i, Fits (r i) (box i)) :
    AtVertices κ c box N vertices := by
  intro i hi z hz k
  obtain ⟨η,ψ,hobs,ha,he⟩ := h i hi k
  apply (hf k).within (hp.planet k).1 hobs ha he
  exact hobs.nearby hd
    ((norm_le_pi_norm (z-(vertices i).center).1 k).trans ((fstNorm _).trans hz))
    ((norm_le_pi_norm (z-(vertices i).center).2 k).trans ((sndNorm _).trans hz))

end SJSUAnalysis.Orbital
end
