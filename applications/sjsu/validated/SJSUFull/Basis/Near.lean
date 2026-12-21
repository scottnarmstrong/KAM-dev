/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Basis.Control
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Variation in the coordinates of the recorded frame. Both a map and
its right inverse have an estimate based on one forward defect.
-/

public section
noncomputable section
namespace SJSUBasis
variable {n : Nat} {F G : Vec n → Vec n} {a b d : ℝ}

structure Defect (F : Vec n → Vec n) (d : ℝ) : Prop where
  nonnegative : 0 ≤ d
  bound : ∀ x r, 0 ≤ r → bounded x r → ∀ i, |x i - F x i| ≤ r*d

structure Near (F : Vec n → Vec n) (a : ℝ) : Prop where
  one : 1 ≤ a
  error : Defect F (a-1)

theorem identity : Near (id : Vec n → Vec n) 1 := by
  refine ⟨le_rfl,⟨by simp,?_⟩⟩
  intro x r _ _ i
  simp

theorem Near.effect (ha : Near F a) (x : Vec n) (r : ℝ) (hr : 0 ≤ r)
    (hx : bounded x r) : bounded (F x) (r*a) := by
  intro i
  have h := (triangle (F x i) (x i))
  rw [abs_sub_comm] at h
  refine h.trans ((add_le_add (ha.error.bound _ _ hr hx i) (hx i)).trans ?_)
  exact le_of_eq (by ring)

theorem Near.comp (ha : Near F a) (hb : Near G b) : Near (G ∘ F) (a*b) := by
  have h := one_le_mul_of_one_le_of_one_le ha.one hb.one
  refine ⟨h,⟨sub_nonneg.mpr h,?_⟩⟩
  intro x r hr hx i
  have q := hb.error.bound (F x) _ (mul_nonneg hr (zero_le_one.trans ha.one))
    (ha.effect x r hr hx) i
  have tri : |x i-G (F x) i| ≤ |x i-F x i| + |F x i-G (F x) i| := by
    simpa only [sub_add_sub_cancel] using abs_add_le (x i-F x i) (F x i-G (F x) i)
  refine tri.trans ((add_le_add (ha.error.bound _ _ hr hx i) q).trans ?_)
  exact le_of_eq (by ring)

theorem Near.mono (ha : Near F a) (hb : a ≤ b) : Near F b := by
  have h := ha.one.trans hb
  refine ⟨h,⟨sub_nonneg.mpr h,?_⟩⟩
  intro x r hr hx i
  exact (ha.error.bound x r hr hx i).trans
    (mul_le_mul_of_nonneg_left (sub_le_sub_right hb 1) hr)

theorem Defect.forward (hd : Defect F d) (ha : 1 ≤ a) (h : 1 ≤ (1-d)*a) :
    Near F a := by
  have hs : d ≤ a-1 := by nlinarith [hd.nonnegative]
  refine ⟨ha,⟨sub_nonneg.mpr ha,?_⟩⟩
  intro x r hr hx i
  exact (hd.bound x r hr hx i).trans (mul_le_mul_of_nonneg_left hs hr)

theorem Defect.reverse (hd : Defect F d) (hg : ∀ x, F (G x) = x)
    (ha : 1 ≤ a) (h : 1 ≤ (1-d)*a) : Near G a := by
  have h0 := zero_le_one.trans ha
  refine ⟨ha,⟨sub_nonneg.mpr ha,?_⟩⟩
  intro x r hr hx i
  obtain ⟨k,_,kmax⟩ := Finset.exists_max_image Finset.univ
    (fun j => |G x j|) ⟨i,Finset.mem_univ _⟩
  have hmax : bounded (G x) |G x k| := fun j => kmax j (Finset.mem_univ _)
  have he := hd.bound (G x) _ (abs_nonneg _) hmax
  rw [hg] at he
  have hsum := (triangle (G x k) (x k)).trans (add_le_add (he k) (hx k))
  have hk : |G x k| ≤ r*a := by
    have q := mul_le_mul_of_nonneg_right h (abs_nonneg (G x k))
    have z := mul_le_mul_of_nonneg_left hsum h0
    linarith
  rw [abs_sub_comm]
  refine (he i).trans ((mul_le_mul_of_nonneg_right hk hd.nonnegative).trans ?_)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith) hr

end SJSUBasis
end
