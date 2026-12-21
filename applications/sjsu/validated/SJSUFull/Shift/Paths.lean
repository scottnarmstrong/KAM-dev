/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Shift.Mesh
public import SJSUFull.Long.VariableChain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! Two ordinary chains on parts of the same original sequence. -/

public section
noncomputable section
namespace SJSUShift
open SJSUAnalysis SJSULong
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {A : E → E} {T n k i : ℕ} {ε D Q L r₀ : ℝ} {U V r : ℕ → ℝ}
variable {v : ℕ → Vertex E} {j : ℕ → Jet E} {x : E × E}

structure Interior (T n k : ℕ) : Prop where
  left : n ≤ k
  right : k+n ≤ 4*T

theorem Interior.past (a : Interior T n k) (hi : i < n) :
    k-(i+1) < 4*T ∧ k-(i+1)+1 = k-i := by
  obtain ⟨hl,hr⟩ := a
  omega

theorem Interior.center (a : Interior T n k) : k ≤ 4*T :=
  (Nat.le_add_right k n).trans a.right

theorem Interior.future (a : Interior T n k) (hi : i ≤ n) : k+i ≤ 4*T :=
  (Nat.add_le_add_left hi k).trans a.right

@[expose] def back (v : ℕ → Vertex E) (j : ℕ → Jet E) (k i : ℕ) :=
  mirror (before v j (k-i))

@[expose] def reflectStep (j : ℕ → Jet E) (k i : ℕ) := reverse (j (k-(i+1)))

@[expose] def ahead (U : ℕ → ℝ) (k i : ℕ) := U (k+i)
@[expose] def behind (U : ℕ → ℝ) (k i : ℕ) := U ((k-(i+1))-1)

structure Jumps (L : ℝ) (U V : ℕ → ℝ) : Prop where
  center : ∀ i, 0 ≤ U i
  width : ∀ i, U i ≤ 1/10^13
  frame : ∀ i, 0 ≤ V i
  small : ∀ i, V i ≤ 1/100
  product : ∀ i, L*V i ≤ 1/101

structure Plan (n : ℕ) (ε D Q L : ℝ) (U V r : ℕ → ℝ) : Prop where
  tiny : ∀ i ≤ n, wide * r i ≤ 9/10^13
  advance : ∀ i < n,
    r i + delta wide (factor L) ε D Q (U i) (V i) (r i) ≤ r (i+1)

@[expose] def Short (A : E → E) (n : ℕ) (v : ℕ → Vertex E) (j : ℕ → Jet E)
    (ε D Q L : ℝ) (U V r : ℕ → ℝ) :=
  VariableChain A n v j (fun _ ↦ wide) (fun _ ↦ factor L) r ε D Q U V

namespace Mesh
variable (h : Mesh A (4*T) v j ε D Q L U V) (b : Jumps L U V)
include h

theorem forward (a : Interior T n k) (p : Plan n ε D Q L (ahead U k) (ahead V k) r) :
    Short A n (fun i ↦ v (k+i)) (fun i ↦ j (k+i)) ε D Q L (ahead U k) (ahead V k) r := by
  refine ⟨fun i hi ↦ enlarge (h.control _ (a.future hi)) (by norm_num [wide]) ?_,
    fun i hi ↦ enlarge_valid (h.valid _ (a.future hi)) (by norm_num [wide]),
    fun i hi ↦ h.join (k+i) (a.future hi),fun i hi ↦ ?_,p.advance⟩
  · have hl := (h.control 0 (Nat.zero_le _)).C_nonneg
    unfold factor
    linarith
  · exact (p.tiny i hi.le).trans (by norm_num)

variable [FiniteDimensional ℝ E]
include b

theorem other (hi : i ≤ 4*T) : Controlled (before v j i) wide (factor L) :=
  (h.near b.center b.frame hi).control (h.control _ hi) (b.small _) (b.product _)

theorem backward (a : Interior T n k) (p : Plan n ε D Q L (behind U k) (behind V k) r) :
    Short A n (back v j k) (reflectStep j k) ε D Q L (behind U k) (behind V k) r := by
  refine ⟨fun i _ ↦ mirror_control (h.other b ((Nat.sub_le _ _).trans a.center)),
    fun i hi ↦ ?_,fun i hi ↦ ?_,fun i hi ↦ (p.tiny i hi.le).trans (by norm_num),p.advance⟩
  · have bound := (a.past hi).1
    exact reverse_valid (h.valid _ bound) (h.other b bound)
  · have link := h.reverse_join b.center b.frame (a.past hi).1
    rw [(a.past hi).2] at link
    exact link

theorem reverse_start (a : Interior T n k) (hx : Inside (v k) x r₀)
    (jump : r₀ + factor L * (U (k-1) + V (k-1) * r₀) ≤ r 0) :
    Inside (back v j k 0) (flip x) (r 0) :=
  mirror_inside ((h.near b.center b.frame a.center).start
    (h.other b a.center) hx (b.frame _) jump)

end Mesh
end SJSUShift
end
