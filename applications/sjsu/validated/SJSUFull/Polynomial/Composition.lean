/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Polynomial.JacProbe
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Combining the directed edge terms and the solar reflex acceleration. -/
public section
noncomputable section
namespace SJSUPacked
open Set SJSUAnalysis SJSUAnalysis.Edge

abbrev Masses := Fin 3 → ℤ
@[expose] def mass (m : Masses) (i : Fin 3) : ℝ := (m i : ℝ)/2^160

@[expose] def other (i : Fin 3) : Fin 3 := if i = 0 then 1 else 0
@[expose] def last (i : Fin 3) : Fin 3 := if i = 2 then 1 else 2

theorem ne_other (i : Fin 3) : i ≠ other i := by fin_cases i <;> decide
theorem ne_last (i : Fin 3) : i ≠ last i := by fin_cases i <;> decide

theorem erase_sum (f : Fin 3 → ℝ) (i : Fin 3) :
    ∑ k ∈ Finset.univ.erase i, f k = f (other i) + f (last i) := by
  have hh := Finset.sum_erase_add _ f (Finset.mem_univ i)
  rw [Fin.sum_univ_three] at hh
  fin_cases i <;> norm_num [other,last] at * <;> linarith

@[expose] def combination (m : Masses) (i : Fin 3) (f g : Fin 3 → ℤ) :=
  f i*2^160 + f 0*m 0 + f 1*m 1 + f 2*m 2 +
  g (other i)*m (other i) + g (last i)*m (last i)

variable {m : Masses} {n e h : ℕ}
variable {f : ℝ → Configuration 2} {g : ℝ → Mutual 2}

theorem promoted (i : Fin 3) {z : ℝ → ℝ} {a : ℤ} (q : Code z a n e h)
    (hm : ∀ i, (m i).natAbs ≤ 2^160) :
    Code (fun t ↦ z t * mass m i) (a*m i) n (e+160) (h*2^160) := by
  exact (q.mul (Code.literal (m i) 160)).cap (Nat.mul_le_mul_left _ (hm i))

theorem negative_assembly (m : Masses) (f : Configuration 2) (g : Mutual 2)
    (i : Fin 3) (a : Fin 2) :
    -assemble (mass m) f g i a = f i a + f 0 a*mass m 0 + f 1 a*mass m 1 +
      f 2 a*mass m 2 + g i (other i) a*mass m (other i) +
      g i (last i) a*mass m (last i) := by
  simp only [assemble,Pi.sub_apply,Pi.neg_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [Fin.sum_univ_three,erase_sum]
  ring

theorem assembled {p q : Fin 3 → ℤ} (hm : ∀ i, (m i).natAbs ≤ 2^160)
    (i : Fin 3) (a : Fin 2)
    (star : ∀ k, Code (fun t ↦ f t k a) (p k) n e h)
    (pair : ∀ k, i ≠ k → Code (fun t ↦ g t i k a) (q k) n e h) :
    Code (fun t ↦ -assemble (mass m) (f t) (g t) i a) (combination m i p q)
      n (e+160) (6*(h*2^160)) := by
  have h₀ := (star i).promote 160
  have h₁ := h₀.add (promoted 0 (star 0) hm)
  have h₂ := h₁.add (promoted 1 (star 1) hm)
  have h₃ := h₂.add (promoted 2 (star 2) hm)
  have h₄ := h₃.add (promoted (other i) (pair _ (ne_other i)) hm)
  have h₅ := h₄.add (promoted (last i) (pair _ (ne_last i)) hm)
  simp only [max_self] at h₅
  simp only [negative_assembly]
  exact h₅.cap (by omega)

theorem sub_bound {r s b : ℝ} (h : |r + -s| ≤ b) : |s-r| ≤ b := by
  rw [abs_sub_comm,sub_eq_add_neg]
  exact h

end SJSUPacked
end
