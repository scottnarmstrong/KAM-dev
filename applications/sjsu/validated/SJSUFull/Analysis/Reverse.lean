/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Analysis.Chain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
Time reversal for a force depending only on the positions. Positive and
negative calculations can take unrelated initial frames.
-/

public section
noncomputable section
namespace SJSUAnalysis
open Set
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Reverse velocities and keep positions. -/
@[expose] def flip (z : E × E) : E × E := (z.1,-z.2)

omit [NormedSpace ℝ E] in
theorem flip_flip (z : E × E) : flip (flip z) = z := by simp only [flip, neg_neg]

omit [NormedSpace ℝ E] in
theorem flip_dist (x y : E × E) : ‖flip x - flip y‖ = ‖x - y‖ := by
  simp only [flip, Prod.norm_def, Prod.fst_sub, Prod.snd_sub, neg_sub_neg, norm_sub_rev y.2]

variable {A : E → E} {x y : ℝ → E × E} {a b c : ℝ}
theorem Follows.right (h : Follows A x a c) (hab : a ≤ b) : Follows A x b c := by
  intro t ht
  have sub : Icc b c ⊆ Icc a c := Icc_subset_Icc_left hab
  exact (h t (sub ht)).mono sub

theorem Follows.reverse (h : Follows A x a b) :
    Follows A (fun s ↦ flip (x (-s))) (-b) (-a) := by
  intro t ht
  have maps : MapsTo (fun s ↦ -s) (Icc (-b) (-a)) (Icc a b) := by
    intro s hs
    exact ⟨le_neg.mpr hs.2, neg_le.mpr hs.1⟩
  have hd := (h _ (maps ht)).scomp t (hasDerivAt_neg t).hasDerivWithinAt maps
  rw [neg_one_smul] at hd
  have hq := (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivWithinAt t hd
  have hv := (ContinuousLinearMap.snd ℝ E E).hasFDerivAt.comp_hasDerivWithinAt t hd
  have hh := hq.prodMk hv.neg
  change HasDerivWithinAt (fun s ↦ flip (x (-s))) (-(x (-t)).2, -(-A (x (-t)).1))
    (Icc (-b) (-a)) t at hh
  rw [neg_neg] at hh
  exact hh

theorem Follows.reverseFromZero (h : Follows A x 0 b) :
    Follows A (fun s ↦ flip (x (-s))) (-b) 0 := by
  simpa only [neg_zero] using h.reverse

theorem Follows.reverseToZero (h : Follows A x (-b) 0) :
    Follows A (fun s ↦ flip (x (-s))) 0 b := by
  simpa only [neg_zero, neg_neg] using h.reverse

/-- Assemble the two calculations. The output vertex estimates use the
coordinates of the input states, in particular the negative-time velocities
have reverted to physical sign. -/
theorem twoSided [CompleteSpace E] {N : ℕ} {x₀ : E × E}
    {v₁ v₂ : ℕ → Vertex E} {j₁ j₂ : ℕ → Jet E}
    {B₁ B₂ C₁ C₂ r₁ r₂ : ℕ → ℝ} {ε D Q U V : ℝ}
    (hp : Chain A N v₁ j₁ B₁ C₁ r₁ ε D Q U V)
    (hm : Chain A N v₂ j₂ B₂ C₂ r₂ ε D Q U V)
    (ip : Inside (v₁ 0) x₀ (r₁ 0)) (im : Inside (v₂ 0) (flip x₀) (r₂ 0)) :
    ∃ x, x 0 = x₀ ∧ Follows A x (-(years N)) (years N) ∧
      (∀ y, y 0 = x₀ → Follows A y (-(years N)) (years N) →
        EqOn x y (Icc (-(years N)) (years N))) ∧
      ∀ i, i ≤ N → ‖x (years i) - (v₁ i).center‖ ≤ B₁ i * r₁ i ∧
        ‖x (-(years i)) - flip (v₂ i).center‖ ≤ B₂ i * r₂ i := by
  obtain ⟨p,hp₀,dp,up,bp,_⟩ := hp.confinement ip
  obtain ⟨m,hm₀,dm,um,bm,_⟩ := hm.confinement im
  let l := fun s ↦ flip (m (-s))
  have hl : l 0 = x₀ := by simp only [l, neg_zero, hm₀, flip_flip]
  have join : l 0 = p 0 := hl.trans hp₀.symm
  have ht := years_nonneg N
  refine ⟨glue 0 l p, (glue_left _ _ _ le_rfl).trans hl,
    dm.reverseFromZero.glue dp (neg_nonpos.mpr ht) ht join, ?_, ?_⟩
  · intro y hy dy t tmem
    rcases le_total t 0 with lt | gt
    · rw [glue_left _ _ _ lt]
      have hrev := (dy.restrict ht).reverseToZero
      have hval := um _ (by simp only [neg_zero, hy]) hrev
        (show -t ∈ Icc 0 (years N) from ⟨neg_nonneg.mpr lt,neg_le.mpr tmem.1⟩)
      simpa only [l, neg_neg, flip_flip] using congrArg flip hval
    · rw [glue_right join gt]
      exact up y hy (dy.right (neg_nonpos.mpr ht)) ⟨gt,tmem.2⟩
  · intro i hi
    have hu := years_nonneg i
    rw [glue_right join hu, glue_left _ _ _ (neg_nonpos.mpr hu)]
    simp only [l, neg_neg, flip_dist]
    exact ⟨bp i hi, bm i hi⟩

end SJSUAnalysis
end
