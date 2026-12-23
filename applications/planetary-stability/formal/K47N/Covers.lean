/-
Copyright (c) 2026. All rights reserved.
-/
module
public import K47N.MaskProof
public import K47N.Shared
import Mathlib.Tactic.Ring

/-!
# Replacing measured coefficient bounds by upper bounds
-/

public section
namespace K47N
open K47.Packed

structure Covers (v w : Word) : Prop where
  code : v.code = w.code
  length : v.length = w.length
  bound : w.bound ≤ v.bound

namespace Covers
variable {x y u v : Word}

theorem refl (w : Word) : Covers w w := ⟨rfl,rfl,le_rfl⟩

theorem neg (a : Covers x y) : Covers x.neg y.neg :=
  ⟨congrArg Neg.neg a.code,a.length,a.bound⟩

theorem plus (a : Covers x y) (d : Covers u v) : Covers (x.plus u) (y.plus v) := by
  refine ⟨?_,?_,Nat.add_le_add a.bound d.bound⟩ <;>
    simp only [Word.plus,a.code,d.code,a.length,d.length]

theorem minus (a : Covers x y) (d : Covers u v) : Covers (x.minus u) (y.minus v) :=
  a.plus d.neg

theorem times (a : Covers x y) (d : Covers u v) : Covers (x.times u) (y.times v) := by
  constructor
  · simp only [Word.times,a.code,d.code]
  · simp only [Word.times,a.length,d.length]
  · simp only [Word.times,a.length,d.length]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ a.bound) d.bound

theorem scale (a : Covers x y) (z : ℤ) : Covers (x.scale z) (y.scale z) :=
  ⟨congrArg (fun t ↦ t*z) a.code,a.length,Nat.mul_le_mul_right _ a.bound⟩

theorem sum {f g : ℕ → Word} (r : ∀ i, Covers (f i) (g i)) (n : ℕ) :
    Covers (Word.sum f n) (Word.sum g n) := by
  induction n with
  | zero => exact refl _
  | succ n ih => exact ih.plus (r n)

theorem assemble {f g : ℕ → ℕ → Word} (r : ∀ i j, Covers (f i j) (g i j)) (i : ℕ) :
    Covers (K47.Packed.assemble f i) (K47.Packed.assemble g i) := by
  unfold K47.Packed.assemble
  dsimp only
  apply neg
  apply plus
  · exact ((r i 4).scale _).plus (sum (fun j ↦ (r j 4).scale _) 4)
  · apply sum
    intro j
    split
    · exact refl _
    · exact (r i j).scale _

theorem dx {f g : Shared.Matrix Word} (r : ∀ i a, Covers (f i a) (g i a)) (i j a : ℕ) :
    Covers (Shared.dx f i j a) (Shared.dx g i j a) := by
  unfold Shared.dx
  split
  · exact r _ _
  · exact (r _ _).minus (r _ _)

theorem le (a : Covers x y) {k d m n : ℕ} (h : Digits.le x k d m n = true) :
    Digits.le y k d m n = true := by
  simp only [Digits.le,Bool.and_eq_true,decide_eq_true_eq] at h ⊢
  rw [Digits.size,a.code,a.length] at h
  exact ⟨a.bound.trans_lt h.1,h.2⟩

end Covers
end K47N
end
