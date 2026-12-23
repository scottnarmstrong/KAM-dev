/-
Copyright (c) 2026. All rights reserved.
-/
module
public import K47.Dynamics
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Conversion between time units

Changing the speed unit also changes the numerical value of each gravitational
parameter. These lemmas convert solutions in either direction.
-/

@[expose] public section
noncomputable section
namespace K47
open Set
variable {n d : ℕ}

theorem scale_gravity (r κ : ℝ) (q : Fin d → ℝ) :
    gravity (r^2 * κ) q = (r^2) • gravity κ q := by
  rw [gravity, gravity, smul_smul, mul_div_assoc]

theorem scale_newton (r κ : ℝ) (c : Fin n → ℝ) (q : Positions n d) :
    newton (r^2 * κ) c q = (r^2) • newton κ c q := by
  funext i
  simp only [newton, scale_gravity, Pi.smul_apply, smul_sub, smul_neg,
    Finset.smul_sum, smul_comm (r^2)]

def rescale (r : ℝ) (x : ℝ → RelativeState n d) (t : ℝ) : RelativeState n d := scale r (x (r*t))

theorem Follows.rescale {x : ℝ → RelativeState n d} {c : Fin n → ℝ} {κ r T U : ℝ}
    (hx : Follows (newton κ c) x 0 T) (hr : 0 ≤ r) (htime : r * U = T) :
    Follows (newton (r^2 * κ) c) (K47.rescale r x) 0 U := by
  intro t ht
  have maps : MapsTo (fun s ↦ r * s) (Icc 0 U) (Icc 0 T) := fun s hs ↦
    ⟨mul_nonneg hr hs.1, (mul_le_mul_of_nonneg_left hs.2 hr).trans_eq htime⟩
  have hd : HasDerivWithinAt (fun s ↦ r*s) r (Icc 0 U) t := by
    simpa only [mul_one] using ((hasDerivAt_id' t).const_mul r).hasDerivWithinAt (s := Icc 0 U)
  have hu := (hx _ (maps ht)).scomp t hd maps
  have q := ((
    ContinuousLinearMap.fst ℝ (Positions n d) (Positions n d)).hasFDerivAt.comp_hasDerivWithinAt
    t hu)
  have v := ((
    ContinuousLinearMap.snd ℝ (Positions n d) (Positions n d)).hasFDerivAt.comp_hasDerivWithinAt
    t hu).const_smul r
  have z : HasDerivWithinAt (K47.rescale r x)
      (r • (x (r*t)).2, r • r • newton κ c (x (r*t)).1) (Icc 0 U) t := q.prodMk v
  rw [smul_smul, ← sq, ← scale_newton] at z
  exact z

theorem scale_inverse {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (x : E × E) :
    scale 256 (scale (1/256) x) = x := by
  simp [scale, smul_smul]

theorem scale_shrinks {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (x y : E × E) :
    ‖scale (1/256) x - scale (1/256) y‖ ≤ ‖x - y‖ := by
  rw [Prod.norm_def,Prod.fst_sub,Prod.snd_sub]
  dsimp only [scale]
  rw [← smul_sub,norm_smul]
  refine max_le (fst_le (x-y)) (le_trans ?_ (snd_le (x-y)))
  exact mul_le_of_le_one_left (norm_nonneg _) (by norm_num)

end K47
end
end
