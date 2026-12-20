/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Analysis.Reverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
Comparison in the real numbers. A single inequality at R suffices for
a time-dependent radius through N steps.
-/

public section
noncomputable section
namespace SJSUAnalysis

variable {B C ε D Q U V R M : ℝ} {N i : ℕ}

/-- A sufficient scalar test with constant bounds. -/
structure Comparison (N : ℕ) (M B C ε D Q U V R : ℝ) : Prop where
  B0 : 0 ≤ B
  C0 : 0 ≤ C
  ε0 : 0 ≤ ε
  D0 : 0 ≤ D
  Q0 : 0 ≤ Q
  U0 : 0 ≤ U
  V0 : 0 ≤ V
  R0 : 0 ≤ R
  time : (N : ℝ) < M
  slack : M ≤ 101 * (M - N)
  step : M * delta B C ε D Q U V R ≤ R
  small : B * (101*R) ≤ 1/1000

/-- Reciprocal upper solution, evaluated only for i less than M. -/
@[expose] def radius (M R : ℝ) (i : ℕ) := (M/(M-i))*R

theorem delta_scale {a : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C) (hε : 0 ≤ ε)
    (hD : 0 ≤ D) (hQ : 0 ≤ Q) (hU : 0 ≤ U) (hV : 0 ≤ V) (hR : 0 ≤ R) (ha : 1 ≤ a) :
    delta B C ε D Q U V (a*R) ≤ a^2 * delta B C ε D Q U V R := by
  have h₁ : 0 ≤ a^2-1 := by nlinarith only [ha]
  have h₂ : 0 ≤ a^2-a := by nlinarith only [ha]
  let j := C * (4/15 * (ε + Q * (ε/30)^2) + U)
  let k := C * (4/15 * (D + Q * (8*B/3) * (ε/30)) + V)
  have hj : 0 ≤ j := by
    dsimp only [j]
    positivity
  have hk : 0 ≤ k := by
    dsimp only [k]
    positivity
  apply sub_nonneg.mp
  have hid : a^2 * delta B C ε D Q U V R - delta B C ε D Q U V (a*R) =
      (a^2-1)*j + (a^2-a)*k*R := by
    dsimp only [delta, forcing, ell, j, k]
    ring
  rw [hid]
  exact add_nonneg (mul_nonneg h₁ hj) (mul_nonneg (mul_nonneg h₂ hk) hR)

namespace Comparison
variable (h : Comparison N M B C ε D Q U V R)
include h

theorem positive : 0 < M := lt_of_le_of_lt (Nat.cast_nonneg N) h.time

theorem initial : radius M R 0 = R := by
  simp only [radius, Nat.cast_zero, sub_zero, div_self h.positive.ne', one_mul]

theorem cap (hi : i ≤ N) : radius M R i ≤ 101*R := by
  have hn : (i : ℝ) ≤ N := Nat.cast_le.mpr hi
  have d : 0 < M-i := sub_pos.mpr (hn.trans_lt h.time)
  exact mul_le_mul_of_nonneg_right
    ((div_le_iff₀ d).mpr (by linarith only [hn, h.slack])) h.R0

theorem advance (hi : i < N) : radius M R i +
    delta B C ε D Q U V (radius M R i) ≤ radius M R (i+1) := by
  have hsucc : ((i:ℝ)+1) < M := by
    have hi' : ((i+1:ℕ):ℝ) ≤ N := Nat.cast_le.mpr hi
    rw [Nat.cast_add, Nat.cast_one] at hi'
    exact hi'.trans_lt h.time
  let d := M - i
  have hd : 0 < d := by dsimp only [d]; linarith only [hsucc]
  have he : 0 < d-1 := by dsimp only [d]; linarith only [hsucc]
  have ha : 1 ≤ M/d := (one_le_div hd).mpr (sub_le_self _ (Nat.cast_nonneg i))
  have step := (le_div_iff₀' h.positive).mpr h.step
  have hu := (delta_scale h.B0 h.C0 h.ε0 h.D0 h.Q0 h.U0 h.V0 h.R0 ha).trans
    (mul_le_mul_of_nonneg_left step (sq_nonneg _))
  have hf : (M/d)^2 * (R/M) = M*R/d^2 := by
    have := h.positive
    field_simp
  have hg : M*R/d^2 ≤ M*R/(d*(d-1)) := by
    apply div_le_div_of_nonneg_left (mul_nonneg h.positive.le h.R0) (mul_pos hd he)
    rw [sq]
    exact mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one) hd.le
  have hx : M/(d-1)*R - M/d*R = M*R/(d*(d-1)) := by
    field_simp
    ring
  rw [hf] at hu
  rw [radius, radius, Nat.cast_add, Nat.cast_one, ← sub_sub]
  exact (le_sub_iff_add_le'.mp ((hu.trans hg).trans_eq hx.symm))

end Comparison

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Supply local checks and a single real comparison to construct the
hypotheses of the orbit theorem. -/
theorem Comparison.chain (h : Comparison N M B C ε D Q U V R)
    {A : E → E} {v : ℕ → Vertex E} {j : ℕ → Jet E}
    (hv : ∀ i, i ≤ N → Controlled (v i) B C)
    (hj : ∀ i, i < N → Valid (j i) A ε D Q B)
    (hc : ∀ i, i < N → Joins (j i) (v i) (v (i+1)) U V) :
    Chain A N v j (fun _ ↦ B) (fun _ ↦ C) (radius M R) ε D Q U V :=
  ⟨hv, hj, hc, fun _ hi ↦ (mul_le_mul_of_nonneg_left (h.cap hi.le) h.B0).trans h.small,
    fun _ hi ↦ h.advance hi⟩

end SJSUAnalysis
end
