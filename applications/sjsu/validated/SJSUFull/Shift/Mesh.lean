/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Shift.Near
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
Physical data on the long interval. At index i > 0 the second candidate
vertex uses the endpoint of step i-1, before the original recentering.
-/

public section
noncomputable section
namespace SJSUShift
open SJSUAnalysis
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

@[expose] def before (v : ℕ → Vertex E) (j : ℕ → Jet E) : ℕ → Vertex E
  | 0 => v 0
  | i+1 => last (j i)

@[expose] def wide : ℝ := 6 + 1/100
@[expose] def factor (L : ℝ) := 101/100*L

structure Mesh (A : E → E) (N : ℕ) (v : ℕ → Vertex E) (j : ℕ → Jet E)
    (ε D Q L : ℝ) (U V : ℕ → ℝ) : Prop where
  control : ∀ i ≤ N, Controlled (v i) 6 L
  valid : ∀ i < N, Valid (j i) A ε D Q 6
  join : ∀ i < N, Joins (j i) (v i) (v (i+1)) (U i) (V i)

variable {A : E → E} {N i : ℕ} {ε D Q L u w : ℝ} {U V : ℕ → ℝ}
variable {v : ℕ → Vertex E} {j : ℕ → Jet E} {B C r : ℕ → ℝ}

theorem enlarge {a b c d : ℝ} {w : Vertex E} (h : Controlled w a b)
    (hac : a ≤ c) (hbd : b ≤ d) : Controlled w c d := by
  refine ⟨h.B_nonneg.trans hac,h.C_nonneg.trans hbd,?_,?_⟩
  · intro x
    exact (h.bound x).trans (mul_le_mul_of_nonneg_right hac (norm_nonneg _))
  · intro x
    obtain ⟨y,hy,hb⟩ := h.solve x
    exact ⟨y,hy,hb.trans (mul_le_mul_of_nonneg_right hbd (norm_nonneg _))⟩

theorem enlarge_valid {a b : ℝ} {p : Jet E} (h : Valid p A ε D Q a)
    (hab : a ≤ b) : Valid p A ε D Q b :=
  { h with
    B_nonneg := h.B_nonneg.trans hab
    frameInitial := fun w ↦ (h.frameInitial w).trans
      (mul_le_mul_of_nonneg_right hab (norm_nonneg _)) }

theorem mesh (h : Chain A N v j B C r ε D Q u w)
    (hB : ∀ i ≤ N, B i ≤ 6) (hC : ∀ i ≤ N, C i ≤ L) :
    Mesh A N v j ε D Q L (fun _ ↦ u) (fun _ ↦ w) :=
  ⟨fun i hi ↦ enlarge (h.control i hi) (hB _ hi) (hC _ hi),
   fun i hi ↦ enlarge_valid (h.check i hi) (hB _ hi.le), h.join⟩

variable (h : Mesh A N v j ε D Q L U V)
include h

theorem Mesh.near (hU : ∀ i, 0 ≤ U i) (hV : ∀ i, 0 ≤ V i) (hi : i ≤ N) :
    Near (before v j i) (v i) (U (i-1)) (V (i-1)) := by
  cases i with
  | zero =>
    exact ⟨by simpa only [before,sub_self,norm_zero] using hU 0,
      fun w ↦ by rw [before,sub_self,norm_zero]; exact mul_nonneg (hV 0) (norm_nonneg w)⟩
  | succ k =>
    have link := h.join k hi
    exact ⟨link.center,link.frame⟩

theorem Mesh.reverse_join (hU : ∀ i, 0 ≤ U i) (hV : ∀ i, 0 ≤ V i) (hi : i < N) :
    Joins (reverse (j i)) (mirror (before v j (i+1))) (mirror (before v j i))
      (U (i-1)) (V (i-1)) := by
  have link := h.join i hi
  have prev := h.near hU hV hi.le
  refine ⟨?_,?_,?_,?_,hV _⟩
  · simp only [before,mirror,last,reverse,backwards,sub_zero]
  · simp only [before,mirror,last,reverse,backwards,sub_zero]
  · change ‖flip ((j i).center (backwards (1/4))) - flip (before v j i).center‖ ≤ _
    rw [backwards,sub_self,flip_dist,← link.start,norm_sub_rev]
    exact prev.center
  · intro w
    change ‖flip ((j i).frame (backwards (1/4)) w) - flip ((before v j i).frame w)‖ ≤ _
    rw [backwards,sub_self,flip_dist,← link.initial,norm_sub_rev]
    exact prev.frame w

end SJSUShift
end
