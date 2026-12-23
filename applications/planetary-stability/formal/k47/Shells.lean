/-
Copyright (c) 2026. All rights reserved.
-/
module
public import K47N.Binary
public import Table7
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation

/-!
# Five disjoint radial bands in the stellar frame

For each of the five bodies, subtract the instantaneous stellar centre.
The distance inequalities also apply when the dates are chosen independently.
-/
@[expose] public section
noncomputable section
namespace K47N
open K47 K47.Log K47.Edge K47.Barycentric Set

/-- All five positions relative to the stellar centre, in Table 7 order. -/
def centred (q : Configuration 3) : Fin 5 → Vec 3 :=
  ![-starCenter q, q 0 - starCenter q, q 1 - starCenter q,
    q 2 - starCenter q, q 3 - starCenter q]

def lower : Fin 5 → ℝ := ![0.020,0.057,0.227,0.627,0.864]
def upper : Fin 5 → ℝ := ![0.023,0.063,0.338,0.773,1.061]

def Shells (q : Configuration 3) : Prop :=
  ∀ i, lower i < len (centred q i) / 4 ∧ len (centred q i) / 4 < upper i

private theorem len_scale {r : ℝ} (hr : 0 < r) (q : Vec 3) :
    len (r • q) = r * len q := by
  simp only [len,sqLen,Pi.smul_apply,smul_eq_mul,mul_pow,← Finset.mul_sum,
    Real.sqrt_mul (sq_nonneg r),Real.sqrt_sq hr.le]

theorem Circumbinary.shells {q : Configuration 3} (h : Circumbinary q) : Shells q := by
  have b := h.all_pairs.solar 0
  have c := h.all_pairs.solar 1
  have d := h.all_pairs.solar 2
  have e := h.all_pairs.solar 3
  norm_num [lowerAU,upperAU,low,high] at b c d e
  have m : 0.26 < fractionB ∧ fractionB < 0.264 := by
    norm_num [fractionB,Data.masses]
  have s : 0.080 < len (starCenter q) ∧ len (starCenter q) < 0.092 := by
    rw [starCenter,len_scale (by linarith only [m.1] : 0 < fractionB)]
    constructor <;> nlinarith only [b.1,b.2,m.1,m.2]
  have bounds (i : Fin 4) :
      len (q i) - 0.092 < len (q i - starCenter q) ∧
        len (q i - starCenter q) < len (q i) + 0.092 := by
    have l := triangle (q i-starCenter q) (starCenter q)
    rw [sub_add_cancel] at l
    have u := triangle (q i) (-starCenter q)
    rw [← sub_eq_add_neg,show len (-starCenter q) = len (starCenter q) by simp [len,sqLen]] at u
    constructor <;> linarith only [s.2,l,u]
  intro i
  fin_cases i <;> norm_num [lower,upper,centred]
  · rw [show len (-starCenter q) = len (starCenter q) by simp [len,sqLen]]
    constructor <;> linarith only [s.1,s.2]
  · rw [starCenter,show q 0 - fractionB • q 0 = (1 - fractionB) • q 0 by rw [sub_smul,one_smul],
      len_scale (by linarith only [m.2] : 0 < 1-fractionB)]
    constructor <;> nlinarith only [b.1,b.2,m.1,m.2]
  · constructor <;> linarith only [c.1,c.2,(bounds 1).1,(bounds 1).2]
  · constructor <;> linarith only [d.1,d.2,(bounds 2).1,(bounds 2).2]
  · constructor <;> linarith only [e.1,e.2,(bounds 3).1,(bounds 3).2]

theorem margins {i j : Fin 5} (h : i < j) : 0.034 ≤ lower j - upper i := by
  fin_cases i <;> fin_cases j <;> norm_num at h <;> norm_num [lower,upper]

theorem Shells.separated {p q : Configuration 3} (hp : Shells p) (hq : Shells q)
    {i j : Fin 5} (h : i < j) :
    0.034 < len (centred q j - centred p i) / 4 := by
  have l := triangle (centred q j - centred p i) (centred p i)
  rw [sub_add_cancel] at l
  linarith only [margins h,(hp i).2,(hq j).1,l]

/-- Initial data use the printed table with a fixed rotation and unit change.
    The two dates in the last assertion can be chosen independently. -/
def FiveBodies (x₀ : State 3) (T : ℝ) : Prop :=
  ∃ u : ℝ → Phase 4 3, u 0 = embed Table7.ratios x₀ ∧
    Follows (absolute Table7.central Table7.ratios) u 0 T ∧
    (∀ v, v 0 = embed Table7.ratios x₀ →
      Follows (absolute Table7.central Table7.ratios) v 0 T → EqOn u v (Icc 0 T)) ∧
    (∀ t ∈ Icc 0 T, barycenter Table7.ratios (u t).1 = 0 ∧
      barycenter Table7.ratios (u t).2 = 0 ∧ Circumbinary (relative (u t).1) ∧
      Shells (relative (u t).1)) ∧
    ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ∀ i j : Fin 5, i < j →
      0.034 < len (centred (relative (u t).1) j - centred (relative (u s).1) i) / 4

theorem Stable.five {x₀ : State 3} {T : ℝ} (h : Stable x₀ T) : FiveBodies x₀ T := by
  obtain ⟨u,h₀,ode,unique,safe⟩ := h
  unfold FiveBodies
  rw [Table7.gravity, Table7.mass_ratios]
  refine ⟨u,h₀,ode,unique,?_,?_⟩
  · intro t ht
    obtain ⟨a,b,c⟩ := safe t ht
    exact ⟨a,b,c,c.shells⟩
  · intro s hs t ht i j hij
    exact (safe s hs).2.2.shells.separated (safe t ht).2.2.shells hij

end K47N
end
end
