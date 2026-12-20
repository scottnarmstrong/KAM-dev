/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Analysis.Newton
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
Applying the residual check to an approximation to the frame, as done
by the external fixed point program. The candidate P can be arbitrary.
-/

public section
noncomputable section
namespace SJSUAnalysis
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {v : Vertex E} {B C p e f : ℝ}

structure RoundedFrame (v : Vertex E) (B p e f : ℝ) : Prop where
  bound : ∀ w, ‖v.frame w‖ ≤ B * ‖w‖
  test : ∃ P G : (E × E) →L[ℝ] (E × E),
    (∀ z, ‖P z‖ ≤ p * ‖z‖) ∧ (∀ z, ‖z - P (G z)‖ ≤ e * ‖z‖) ∧
    ∀ z, ‖G z - v.frame z‖ ≤ f * ‖z‖

structure InvertibleTest (p e f C : ℝ) : Prop where
  pos : 0 ≤ p
  valid : e+p*f < 1
  bound : p ≤ (1-(e+p*f))*C

theorem RoundedFrame.controlled [FiniteDimensional ℝ E] (h : RoundedFrame v B p e f)
    (ht : InvertibleTest p e f C) (hB : 0 ≤ B) (hC : 0 ≤ C) : Controlled v B C := by
  obtain ⟨P,G,hP,hE,hG⟩ := h.test
  refine ⟨hB,hC,h.bound,solveOfResidual hP ?_ ht.valid ht.bound⟩
  intro z
  apply (norm_sub_le_norm_sub_add_norm_sub _ (P (G z)) _).trans
  rw [← map_sub,add_mul,mul_assoc]
  exact add_le_add (hE z) ((hP _).trans (mul_le_mul_of_nonneg_left (hG z) ht.pos))

theorem millionTest : InvertibleTest 11000000 (1/2^12) (18/2^60) 12000000 := by
  constructor <;> norm_num

theorem tenMillionTest : InvertibleTest 110000000 (1/2^12) (12/2^60) 120000000 := by
  constructor <;> norm_num

theorem billionTest : InvertibleTest 11000000000 (1/2^12) (12/2^60) 12000000000 := by
  constructor <;> norm_num

/-- This sharper relation can use any measured upper bound p within the cap. -/
theorem weightedTest (hp : 0 ≤ p) (h : p ≤ 11000000000) :
    InvertibleTest p (1/2^12) (18/2^60) (1001/1000*p) := by
  have he : 1/2^12+p*(18/2^60) ≤ 1/1001 := by linarith only [h]
  refine ⟨hp,by linarith only [he],?_⟩
  linarith only [mul_le_mul_of_nonneg_right he hp]

end SJSUAnalysis
end
