/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Analysis.Measured

/-! The two time directions can have different accumulated upper bounds. -/
public section
noncomputable section
namespace SJSUAnalysis
open Set
variable {d N : ℕ} {a : Tolerances} {κ L ε D Q V R R' ρ u Z Z' : ℝ} {c m : Fin 3 → ℝ}
variable {v v' : ℕ → Vertex (Configuration d)} {j j' : ℕ → PathData d}
variable {z x₀ : State d} {B C B' C' : ℕ → ℝ}

theorem MeasuredPass.both (hp : MeasuredPass κ m z N v j a B C L ε D Q V R ρ u Z)
    (hn : MeasuredPass κ m (flip z) N v' j' a B' C' L ε D Q V R' ρ u Z')
    (hN : 0 < N) (ha : Admissible a ε D) (hm : MassTest κ c m a)
    (reg : Regime d κ c Q) (hε : ε ≤ 1/1000) (hx : ‖x₀-z‖ ≤ ρ) :
    Enclosed κ c x₀ (years N) N v v' := by
  have hs : ‖flip x₀ - flip z‖ ≤ ρ := by rw [flip_dist]; exact hx
  obtain ⟨x,ini,dx,uniq,hv⟩ :=
    twoSided (hp.chain ha hm reg hε) (hn.chain ha hm reg hε) (hp.inside hx) (hn.inside hs)
  refine ⟨x,ini,dx,uniq,?_,?_⟩
  · have hpos := years_nonneg N
    intro t ht
    rcases le_total 0 t with l|l
    · exact hp.apart hN ha hm reg hε hx ini (dx.right (neg_nonpos.mpr hpos)) t ⟨l,ht.2⟩
    · have hr := hn.apart hN ha hm reg hε hs (by simp only [neg_zero,ini])
        (dx.restrict hpos).reverseToZero (-t) ⟨neg_nonneg.mpr l,neg_le.mpr ht.1⟩
      simpa only [flip, neg_neg] using hr
  · intro i hi
    exact ⟨(hv i hi).1.trans (hp.cost.vertex hp.measured hi),
      (hv i hi).2.trans (hn.cost.vertex hn.measured hi)⟩

end SJSUAnalysis
end
