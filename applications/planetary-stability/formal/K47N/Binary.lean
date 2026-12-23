/-
Copyright (c) 2026. All rights reserved.
-/
module
public import K47N.Result
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Circumbinary confinement for the Kepler-47 initial value problem

The Cartesian variables are in quarters of an AU and Julian years.
The explicit radii in this statement are in AU. All three planets and
both stars enter the inertial Newton equations.
-/
@[expose] public section
noncomputable section
namespace K47N
open K47 K47.Log K47.Edge K47.Barycentric Set

/-- B's mass divided by the combined mass of the two stars. -/
def fractionB : ℝ := Data.masses 0 / (1 + Data.masses 0)

/-- Stellar barycentre relative to A, in the coordinates of the equations. -/
def starCenter (q : Configuration 3) : Vec 3 := fractionB • q 0

def distanceAU (q : Configuration 3) (i : Fin 4) : ℝ :=
  len (q i - starCenter q) / 4

structure Circumbinary (q : Configuration 3) : Prop where
  stars : 77/1000 < len (q 0) / 4 ∧ len (q 0) / 4 < 86/1000
  primary : len (starCenter q) / 4 < 24/1000
  secondary : distanceAU q 0 < 86/1000
  inner : 22/100 < distanceAU q 1 ∧ distanceAU q 1 < 34/100
  middle : 62/100 < distanceAU q 2 ∧ distanceAU q 2 < 78/100
  outer : 86/100 < distanceAU q 3 ∧ distanceAU q 3 < 107/100
  all_pairs : InBands q

private theorem scale_len {r : ℝ} (hr : 0 < r) (q : Vec 3) :
    len (r • q) = r * len q := by
  simp only [len,sqLen,Pi.smul_apply,smul_eq_mul,mul_pow,← Finset.mul_sum,
    Real.sqrt_mul (sq_nonneg r),Real.sqrt_sq hr.le]

theorem circumbinary {q : Configuration 3} (h : InBands q) : Circumbinary q := by
  have b := h.solar 0
  have c := h.solar 1
  have d := h.solar 2
  have e := h.solar 3
  norm_num [lowerAU,upperAU,low,high] at b c d e
  have m : 0 < fractionB ∧ fractionB < 27/100 := by
    norm_num [fractionB,Data.masses]
  have s : len (starCenter q) < 92/1000 := by
    rw [starCenter,scale_len m.1]
    nlinarith only [b.1,b.2,m.1,m.2]
  have bound (i : Fin 4) :
      len (q i) - 92/1000 < 4*distanceAU q i ∧
        4*distanceAU q i < len (q i) + 92/1000 := by
    have l := triangle (q i-starCenter q) (starCenter q)
    rw [sub_add_cancel] at l
    have u := triangle (q i) (-starCenter q)
    rw [← sub_eq_add_neg,show len (-starCenter q) = len (starCenter q) by simp [len,sqLen]] at u
    unfold distanceAU
    constructor <;> linarith only [s,l,u]
  refine ⟨?_,?_,?_,?_,?_,?_,h⟩
  · constructor <;> linarith only [b.1,b.2]
  · linarith only [s]
  · unfold distanceAU starCenter
    rw [show q 0 - fractionB • q 0 = (1 - fractionB) • q 0 by rw [sub_smul,one_smul],
      scale_len (by linarith only [m.2] : 0 < 1-fractionB)]
    nlinarith only [b.1,b.2,m.1,m.2]
  · constructor <;> linarith only [c.1,c.2,(bound 1).1,(bound 1).2]
  · constructor <;> linarith only [d.1,d.2,(bound 2).1,(bound 2).2]
  · constructor <;> linarith only [e.1,e.2,(bound 3).1,(bound 3).2]

/-- Every solution in barycentric coordinates with the specified initial
state is the same, and the radial inequalities hold at all real dates. -/
def Stable (x₀ : State 3) (T : ℝ) : Prop :=
  ∃ u : ℝ → Phase 4 3, u 0 = embed Data.masses x₀ ∧
    Follows (absolute (256^2*Data.kappa) Data.masses) u 0 T ∧
    (∀ v, v 0 = embed Data.masses x₀ →
      Follows (absolute (256^2*Data.kappa) Data.masses) v 0 T → EqOn u v (Icc 0 T)) ∧
    ∀ t ∈ Icc 0 T, barycenter Data.masses (u t).1 = 0 ∧
      barycenter Data.masses (u t).2 = 0 ∧ Circumbinary (relative (u t).1)

theorem Motion.stable {x₀ : State 3} {T : ℝ} (h : Motion x₀ T) : Stable x₀ T := by
  obtain ⟨u,h₀,ode,unique,safe⟩ := h
  exact ⟨u,h₀,ode,unique,fun t ht ↦
    ⟨(safe t ht).1,(safe t ht).2.1,circumbinary (safe t ht).2.2⟩⟩

end K47N
end
end
