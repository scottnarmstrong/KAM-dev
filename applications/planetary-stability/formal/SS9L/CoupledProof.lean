/-
Copyright (c) 2026. All rights reserved.
-/
module
public import SS9L.Coupled
public import SS9L.SymmetricProof
public import SS9L.Outcome
import Mathlib.Tactic.Ring

/-!
# Exact agreement of the six-product action with the full tensor test
-/
public section
namespace SS9L.Coupled
open SS9 SS9.Bands SS9.Wide
open SS9L.Shared (Matrix grid_eq table_eq dx)
set_option exponentiation.threshold 2048

private theorem put_eq {A : Matrix Word} {x : ℕ → Word} {a : ℕ} {z : ℤ}
    (h : z = (dot A x a).code) : putCode A x a z = dot A x a := by
  rw [h]
  rfl

theorem action_eq (A : Matrix Word) (x : ℕ → Word) (sym : ∀ a b, A a b = A b a) :
    (action A x).read = dot A x := by
  funext i
  unfold action
  rcases i with _|_|_|i
  · apply put_eq
    simp only [dot,Word.sum,Word.plus,Word.constant,Word.times]
    ring
  · apply put_eq
    simp only [dot,Word.sum,Word.plus,Word.constant,Word.times,sym 1 0]
    ring
  · apply put_eq
    simp only [dot,Word.sum,Word.plus,Word.constant,Word.times,sym 2 0,sym 2 1]
    ring
  · rfl

theorem symmJ (p : Piece) (i j a u : ℕ) : p.J i j a u = p.J i j u a := by
  rw [Piece.J,Piece.J,Symmetric.t_comm p i j a u]

theorem flipJ (p : Piece) {i j : ℕ} (hi : i < 9) (hj : j < 9) : p.J i j = p.J j i := by
  funext a u
  simp only [Piece.J,Piece.tide,Symmetric.edge_comm hi hj]

theorem negate (v u : Word) : (u.minus v).neg = v.minus u := by
  simp only [Word.minus,Word.neg,Word.plus,Nat.max_comm u.length v.length,
    Nat.add_comm u.bound v.bound]
  congr 1
  omega

theorem dot_flip (A : Matrix Word) (Y : Matrix Word) {i j : ℕ} (hi : i < 9) (hj : j < 9)
    (a : ℕ) : (dot A (dx Y i j) a).neg = dot A (dx Y j i) a := by
  have neg (k : ℕ) : (dx Y i j k).neg = dx Y j i k := by
    simp only [dx,hi.ne,hj.ne,ite_false,negate]
  simp only [dot,Word.sum,← neg,Word.constant,Word.plus,Word.neg,Word.times,
    Int.mul_neg,Int.neg_add,Int.neg_zero]

theorem actions_of (J : Shared.Tide) (Y : Matrix Word)
    (sym : ∀ i j a u, J i j a u = J i j u a)
    (flip : ∀ {i j : ℕ}, i < 9 → j < 9 → J i j = J j i) :
    (actions J Y).read = fun i j ↦ dot (J i j) (dx Y i j) := by
  simp only [actions,grid_eq,table_eq]
  funext i j a
  by_cases e : flipped i j = true
  · obtain ⟨ji,hi⟩ := of_decide_eq_true e
    have hj := lt_trans ji hi
    have other : flipped j i = false := decide_eq_false (by omega : ¬ (i < j ∧ j < 9))
    simp only [e,other,ite_true,Bool.false_eq_true,ite_false,
      action_eq _ _ (sym j i)]
    rw [flip hj hi,dot_flip _ Y hj hi]
  · simp only [e,Bool.false_eq_true,ite_false,action_eq _ _ (sym i j)]

theorem actions_eq (p : Piece) (Y : Matrix Word) :
    (actions p.J Y).read = fun i j ↦ dot (p.J i j) (dx Y i j) :=
  actions_of _ _ (symmJ p) (flipJ p)

theorem column_eq (p : Piece) (v w : Matrix ℤ) (k : ℕ) :
    column p v w p.J k = Speed.column p v w p.J k := by
  simp only [column,Speed.column,actions_eq]
  rfl

theorem columns_eq (p : Piece) (v w : Node) : columns p v w = Speed.columns p v w := by
  simp only [columns,Speed.columns,Shared.tidal,grid_eq,table_eq,column_eq]

theorem correct : NextCorrect test := by
  intro p v w left h
  rw [test,columns_eq] at h
  exact next_correct p v w left h

end SS9L.Coupled
end
