/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Shift.Start
public import SJSUFull.Analysis.ContinuousBands
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
Derive small deviations at the original vertices and separation between
them. The reversed step follows the same nominal positions in reverse.
-/

public section
noncomputable section
namespace SJSUShift
open Set SJSUAnalysis SJSUAnalysis.Orbital
variable {d T n k i : ℕ} {ε D Q L κ : ℝ} {U V r : ℕ → ℝ} {c : Fin 3 → ℝ}
variable {v : ℕ → Vertex (Configuration d)} {j : ℕ → Jet (Configuration d)}
variable {y : State d} {x : ℝ → State d}

@[expose] def Clear (N : ℕ) (j : ℕ → Jet (Configuration d)) :=
  ∀ i < N, ∀ t ∈ window, Apart ((j i).center t).1 (21/10) (11/10)

theorem Clear.right (h : Clear (4*T) j) (a : Interior T n k) :
    Clear n (fun i ↦ j (k+i)) :=
  fun _ hi ↦ h _ (a.future hi)

theorem Clear.left (h : Clear (4*T) j) (a : Interior T n k) :
    Clear n (reflectStep j k) :=
  fun _ hi _ ht ↦ h _ (a.past hi).1 _ (maps ht)

theorem cover (hn : 0 < n) (clear : Clear n j)
    (chain : Short (newton κ c) n v j ε D Q L U V r)
    (p : Plan n ε D Q L U V r)
    (hy : Inside (v 0) y (r 0)) {w : ℕ → Vertex (Configuration d)}
    (near : ∀ i ≤ n, ‖(v i).center - (w i).center‖ ≤ 1/10^13) :
    ForwardEnclosed κ c y (years n) n w := by
  obtain ⟨x,ini,dx,uniq,vertices,pos⟩ := SJSULong.VariableChain.confinement chain hy
  refine ⟨x,ini,dx,uniq,?_,?_⟩
  · intro t ht
    obtain ⟨i,hi,τ,hτ,rfl⟩ := locate hn ht
    apply (clear i hi _ hτ).of_near
    apply (pos i hi τ hτ).trans
    have he := (SJSULong.VariableChain.check chain i hi).ε_small
    change ell wide ε (r i) ≤ _
    unfold ell
    linarith only [p.tiny i hi.le,he]
  · intro i hi
    apply (norm_sub_le_norm_sub_add_norm_sub _ (v i).center _).trans
    exact (add_le_add ((vertices i hi).trans (p.tiny _ hi)) (near i hi)).trans (by norm_num)

theorem near_original (h : Mesh (newton κ c) (4*T) v j ε D Q L U V)
    (b : Jumps L U V) (a : Interior T n k) (i : ℕ) :
    ‖(back v j k i).center - (mirror (v (k-i))).center‖ ≤ 1/10^13 := by
  have hh := h.near b.center b.frame ((Nat.sub_le k i).trans a.center)
  change ‖flip (before v j (k-i)).center - flip (v (k-i)).center‖ ≤ _
  rw [flip_dist]
  exact hh.center.trans (b.width _)

end SJSUShift
end
