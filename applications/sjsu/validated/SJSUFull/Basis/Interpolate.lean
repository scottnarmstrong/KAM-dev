/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Between two observations 1/4 of a year apart, control a signed scalar
evaluation by the grid bound and a bound on its second derivative.
-/

public section
noncomputable section
namespace SJSUBasis
open Set

abbrev quarter := Icc (0 : ℝ) (1/4)

structure Arc (f : ℝ → ℝ) (b K : ℝ) : Prop where
  start : f 0 ≤ b
  stop : f (1/4) ≤ b
  continuous : ContinuousOn f quarter
  derivatives : ∃ g h : ℝ → ℝ, ∀ t ∈ interior quarter,
    HasDerivAt f (g t) t ∧ HasDerivAt g (h t) t ∧ -K ≤ h t

variable {f : ℝ → ℝ} {K b t : ℝ}

theorem Arc.convex (a : Arc f b K) :
    ConvexOn ℝ quarter (fun x => f x + (K/2)*x*x) := by
  obtain ⟨g,h,d⟩ := a.derivatives
  refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc _ _)
    (f' := fun x => g x + K*x) (f'' := fun x => h x + K)
    (a.continuous.add (by fun_prop)) ?_ ?_ ?_
  · intro x hx
    have e : HasDerivAt (fun y : ℝ => K/2*y*y) (K*x) x := by
      convert (((hasDerivAt_id' x).const_mul (K/2)).mul (hasDerivAt_id' x)) using 1
      ring
    exact ((d x hx).1.add e).hasDerivWithinAt
  · intro x hx
    have e : HasDerivAt (fun y : ℝ => K*y) K x := by
      simpa using (hasDerivAt_id' x).const_mul K
    exact ((d x hx).2.1.add e).hasDerivWithinAt
  · intro x hx
    linarith [(d x hx).2.2]

theorem Arc.bound (a : Arc f b K) (hk : 0 ≤ K) (ht : t ∈ quarter) : f t ≤ b + K/128 := by
  obtain ⟨ht0,ht1⟩ := ht
  have he := a.convex.2 (left_mem_Icc.mpr (by norm_num)) (right_mem_Icc.mpr (by norm_num))
    (show 0 ≤ 1-4*t by linarith) (show 0 ≤ 4*t by linarith) (by ring)
  simp only [smul_eq_mul] at he
  rw [show (1-4*t)*0 + 4*t*(1/4) = t by ring] at he
  have h0 := mul_le_mul_of_nonneg_left a.start (show 0 ≤ 1-4*t by linarith)
  have h1 := mul_le_mul_of_nonneg_left a.stop (show 0 ≤ 4*t by linarith)
  linarith [mul_nonneg hk (sq_nonneg (t-1/8))]

variable {ι : Type*} {M L : ℝ} {A : ι → ℝ → ℝ}

structure Profile (A : ι → ℝ → ℝ) (b L M : ℝ) : Prop where
  nonnegative : 0 ≤ M
  grid : ∀ i, Arc (A i) b (L*M)
  supremum : IsLUB {x | ∃ i t, t ∈ quarter ∧ A i t = x} M

theorem Profile.upper (p : Profile A b L M) (hL : 0 ≤ L) (hs : L < 128) :
    M ≤ b/(1-L/128) := by
  have h : M ≤ b+(L*M)/128 := by
    apply p.supremum.2
    rintro _ ⟨i,t,ht,rfl⟩
    exact (p.grid i).bound (mul_nonneg hL p.nonnegative) ht
  exact (le_div_iff₀ (by linarith : 0 < 1-L/128)).mpr (by linarith)

end SJSUBasis
end
