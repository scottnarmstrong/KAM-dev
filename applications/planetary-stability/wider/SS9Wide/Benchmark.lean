/-
Copyright (c) 2026. All rights reserved.
-/
module
public import SS9Wide.Continuation
public import SS9Wide.Drift
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# A concrete large input box for the orbital-element test

The epoch separation and speed tests below are unconditional.
The remaining dynamical obligation is explicit in the last theorem.
-/
@[expose] public section
noncomputable section
namespace SS9Wide.Elements
open SS9 SS9.Data SS9.Edge SS9L Set

/-- One kilometre per position and one millimetre per second per velocity. -/
def Benchmark (x : State 3) : Prop :=
  ‖x.1 - initial.1‖ ≤ 1000 / metres ∧
  ‖x.2 - initial.2‖ ≤ (31557600/1000) / metres

def mark : Fin 9 → ℤ := ![36,61,12,-11,-538,789,-1827,-1606,-3049]

theorem mark_separated : ∀ i j : Fin 9, i ≠ j → 20 ≤ |mark i - mark j| := by
  decide +kernel

theorem near_mark (i : Fin 9) :
    |initial.1 i 0 - (mark i:ℝ) / 100| ≤ 1/100 := by
  fin_cases i <;> norm_num [initial,scale,epoch,positions,mark,abs_le]

theorem start_radius (i : Fin 9) :
    30/100 ≤ |initial.1 i (if i = 2 ∨ i = 3 then 1 else 0)| := by
  fin_cases i <;> norm_num [initial,scale,epoch,positions,abs_eq_max_neg]

theorem start_speed : ‖initial.2‖ ≤ 11 := by
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 11)).mpr
  intro i
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 11)).mpr
  intro a
  fin_cases a <;> fin_cases i <;> norm_num [initial,scale,epoch,velocities,abs_le]

theorem Benchmark.safe {x : State 3} (h : Benchmark x) : Safe x := by
  have pos : ‖x.1-initial.1‖ ≤ 1/1000 := h.1.trans (by norm_num [metres])
  have speed : ‖x.2-initial.2‖ ≤ 1 := h.2.trans (by norm_num [metres])
  have close (i : Fin 9) (j : Fin 3) :
      |x.1 i j - initial.1 i j| ≤ 1/1000 := by
    have d := (norm_le_pi_norm (x.1-initial.1) i).trans pos
    have c := (norm_le_pi_norm (x.1 i-initial.1 i) j).trans d
    rwa [Real.norm_eq_abs] at c
  have component (z : Vec 3) (a : Fin 3) : |z a| ≤ len z := by
    have d := (norm_le_pi_norm z a).trans (norm_le_len z)
    rwa [Real.norm_eq_abs] at d
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i
    let j : Fin 3 := if i = 2 ∨ i = 3 then 1 else 0
    have c := abs_sub_abs_le_abs_sub (initial.1 i j) (x.1 i j)
    rw [abs_sub_comm] at c
    have base : 30/100 ≤ |initial.1 i j| := start_radius i
    linarith only [base,c,close i j,component (x.1 i) j]
  · intro i j ne
    have b : (20:ℝ) ≤ |(mark i:ℝ) - mark j| := by exact_mod_cast mark_separated i j ne
    have near (k : Fin 9) : |x.1 k 0 - (mark k:ℝ)/100| ≤ 11/1000 := by
      have m := abs_le.mp (near_mark k)
      have c := abs_le.mp (close k 0)
      rw [abs_le]
      constructor <;> linarith only [m.1,m.2,c.1,c.2]
    have s := abs_le.mp (near i)
    have t := abs_le.mp (near j)
    have d := component (x.1 i - x.1 j) 0
    rw [Pi.sub_apply] at d
    apply le_trans _ d
    rw [le_abs] at b ⊢
    rcases b with b | b
    · exact Or.inl (by linarith only [b,s.1,t.2])
    · exact Or.inr (by linarith only [b,s.2,t.1])
  · linarith only [norm_le_norm_sub_add x.2 initial.2,speed,start_speed]

theorem million_if_controlled (x : State 3) (box : Benchmark x)
    (control : Control x 1000000) : Size.Detailed x 1000000 :=
  detailed box.safe control (by norm_num)

end SS9Wide.Elements
end
end
