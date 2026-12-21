/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Basis.Trial
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
The selected intervals occupy disjoint groups of seventeen quarter years.
The last selected index is strictly before the last step of the trial.
-/

public section
noncomputable section
namespace SJSUBasis.Radius
open Finset

@[expose] def left (i j : ℕ) := 10000*i+9992+j
@[expose] def right (i j : ℕ) := left i j+2000000

theorem limits {i j : ℕ} (hi : i < 199) (hj : j < 17) :
    left i j < 3999999 ∧ right i j < 3999999 := by
  unfold right left
  omega

@[expose] def cells (n : ℕ) : Finset (ℕ × ℕ × ℕ) := range n ×ˢ (range 17 ×ˢ range 2)

@[expose] def index (p : ℕ × ℕ × ℕ) := left p.1 p.2.1 + 2000000*p.2.2

theorem injective {n : ℕ} (hn : n ≤ 199) : Set.InjOn index (cells n) := by
  intro a ha b hb h
  simp only [cells,mem_coe,mem_product,mem_range] at ha hb
  simp only [index,left] at h
  exact Prod.ext (by omega) (Prod.ext (by omega) (by omega))

theorem included {n : ℕ} (hn : n ≤ 199) : (cells n).image index ⊆ range 3999999 := by
  intro l hl
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hl
  simp only [cells,mem_product,mem_range] at hp
  simp only [mem_range,index,left]
  omega

theorem gather (w : ℕ → ℝ) (hw : ∀ i < 3999999, 0 ≤ w i) :
    ∑ i ∈ range 199, ∑ j ∈ range 17, (w (left i j)+w (right i j)) ≤
      ∑ i ∈ range 3999999, w i := by
  have h : ∑ p ∈ cells 199, w (index p) ≤ ∑ i ∈ range 3999999, w i :=
    sum_le_sum_of_injOn index (injective le_rfl) (included le_rfl) (fun _ _ => le_rfl)
      (fun i hi _ => hw i (mem_range.mp hi))
  have two (f : ℕ → ℝ) : ∑ k ∈ range 2, f k = f 0 + f 1 := by
    rw [sum_range_succ,sum_range_one]
  simpa only [cells,sum_product,two,index,Nat.mul_zero,Nat.mul_one,Nat.add_zero,right] using h

end SJSUBasis.Radius
end
