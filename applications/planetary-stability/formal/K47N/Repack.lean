/-
Copyright (c) 2026. All rights reserved.
-/
module
public import K47.PackedInput
public import K47N.Shared
import Mathlib.Tactic.NormNum

/-!
# Changing the packing base while preserving the original test

An arithmetic expression in the input polynomials determines the
same polynomial at both bases. Its length and the growth estimate
for its digits are independent of the base. The smaller-base
no-carry test therefore suffices at both bases.
-/

public section
noncomputable section
namespace K47N
open K47.Packed K47.Coeff Polynomial

structure Same (b c : ℕ) (x y : Word) : Prop where
  length : x.length = y.length
  bound : x.bound = y.bound
  common : ∃ p : Poly, Rep b 1 1 x p ∧ Rep c 1 1 y p

namespace Same
variable {b c : ℕ} {x y u v : Word}

theorem raw (b c : ℕ) (l : List ℤ) :
    Same b c (.prep b l) (.prep c l) := by
  refine ⟨?_,?_,_,K47.Packed.prep b one_pos one_pos l,K47.Packed.prep c one_pos one_pos l⟩
  · induction l <;> simp_all only [Word.prep]
  · induction l <;> simp_all only [Word.prep]

theorem constant (b c : ℕ) (z : ℤ) :
    Same b c (.constant z) (.constant z) :=
  ⟨rfl,rfl,_,Rep.constant b 1 one_pos z,Rep.constant c 1 one_pos z⟩

theorem neg (a : Same b c x y) : Same b c x.neg y.neg := by
  obtain ⟨_,u,v⟩ := a.common
  exact ⟨a.length,a.bound,_,u.neg,v.neg⟩

theorem plus (a : Same b c x y) (d : Same b c u v) : Same b c (x.plus u) (y.plus v) := by
  obtain ⟨_,r,s⟩ := a.common
  obtain ⟨_,t,w⟩ := d.common
  refine ⟨?_,?_,_,r.plus t,s.plus w⟩ <;> simp only [Word.plus,a.length,d.length,a.bound,d.bound]

theorem minus (a : Same b c x y) (d : Same b c u v) : Same b c (x.minus u) (y.minus v) :=
  a.plus d.neg

theorem times (a : Same b c x y) (d : Same b c u v) : Same b c (x.times u) (y.times v) := by
  obtain ⟨_,r,s⟩ := a.common
  obtain ⟨_,t,w⟩ := d.common
  refine ⟨?_,?_,_,r.times t,s.times w⟩ <;> simp only [Word.times,a.length,d.length,a.bound,d.bound]

theorem scale (a : Same b c x y) (z : ℤ) : Same b c (x.scale z) (y.scale z) := by
  obtain ⟨_,r,s⟩ := a.common
  refine ⟨a.length,?_,_,r.multInt z,s.multInt z⟩
  simp only [Word.scale,a.bound]

theorem sum {f g : ℕ → Word} (r : ∀ i, Same b c (f i) (g i)) (n : ℕ) :
    Same b c (Word.sum f n) (Word.sum g n) := by
  induction n with
  | zero => exact constant _ _ _
  | succ n ih => exact ih.plus (r n)

theorem assemble {f g : ℕ → ℕ → Word} (r : ∀ i j, Same b c (f i j) (g i j)) (i : ℕ) :
    Same b c (K47.Packed.assemble f i) (K47.Packed.assemble g i) := by
  unfold K47.Packed.assemble
  dsimp only
  apply neg
  apply plus
  · exact ((r i 4).scale _).plus (sum (fun j ↦ (r j 4).scale _) 4)
  · apply sum
    intro j
    split
    · exact constant _ _ _
    · exact (r i j).scale _

theorem dx {f g : Shared.Matrix Word} (r : ∀ i a, Same b c (f i a) (g i a)) (i j a : ℕ) :
    Same b c (Shared.dx f i j a) (Shared.dx g i j a) := by
  unfold Shared.dx
  split
  · exact r _ _
  · exact (r _ _).minus (r _ _)

theorem safe (a : Same b c x y) (bc : b ≤ c) (h : x.bound < b) : y.bound < c :=
  a.bound ▸ h.trans_le bc

theorem size (a : Same b c x y) (bc : b ≤ c) (h : x.bound < b) :
    x.size b = y.size c := by
  obtain ⟨_,r,s⟩ := a.common
  apply (Nat.cast_inj (R := ℚ)).mp
  rw [(r.output one_pos h).1,(s.output one_pos (a.safe bc h)).1]

theorem lo (a : Same b c x y) (bc : b ≤ c) (h : x.bound < b) :
    low b x.code = low c y.code := by
  obtain ⟨_,r,s⟩ := a.common
  apply (Int.cast_inj (α := ℚ)).mp
  rw [(r.output one_pos h).2,(s.output one_pos (a.safe bc h)).2]

theorem lower (a : Same b c x y) (bc : b ≤ c) (h : x.bound < b) :
    x.lower b = y.lower c := by
  simp only [Word.lower,a.lo bc h,a.size bc h]

theorem le (a : Same b c x y) (bc : b ≤ c) {d m n : ℕ} (h : x.le b d m n = true) :
    y.le c d m n = true := by
  simp only [Word.le,Bool.and_eq_true,decide_eq_true_eq] at h ⊢
  exact ⟨a.safe bc h.1,by rw [← a.size bc h.1];exact h.2⟩

end Same
end K47N
end
end
