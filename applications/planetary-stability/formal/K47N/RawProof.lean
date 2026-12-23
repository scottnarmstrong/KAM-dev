/-
Copyright (c) 2026. All rights reserved.
-/
module
public import K47N.Raw
public import K47N.TidalProof

/-!
# Recovering the complete coefficient bounds from the common shapes
-/
public section
namespace K47N.Raw
open K47 K47.Log K47.Packed
open K47N.Shared (Matrix grid_eq table_eq assembled_eq dx)
open K47N.Narrow (blank)
set_option exponentiation.threshold 2048

theorem action_eq (A : Matrix Word) (x : ℕ → Word) (a : ℕ) :
    (action A x).read a = ((Coupled.action A x).read a).code := by
  match a with
  | 0 | 1 | 2 | _+3 => rfl

theorem actions_eq (J : Shared.Tide) (Y : Matrix Word) :
    (actions J Y).read = fun i j u ↦ ((Coupled.actions J Y).read i j u).code := by
  simp only [actions,Coupled.actions,grid_eq,table_eq]
  funext i j a
  by_cases e : Coupled.flipped i j = true
  · obtain ⟨ji,hi⟩ := of_decide_eq_true e
    have other : Coupled.flipped j i = false := decide_eq_false (by omega : ¬ (i < j ∧ j < 4))
    simp only [e,other,ite_true,Bool.false_eq_true,ite_false,action_eq,Word.neg]
  · simp only [e,Bool.false_eq_true,ite_false,action_eq]

theorem blank_plus (x y : Word) : blank (x.plus y) = (blank x).plus (blank y) := by
  simp [blank,Word.plus]

theorem blank_neg (x : Word) : blank x.neg = (blank x).neg := by simp [blank,Word.neg]

theorem blank_scale (x : Word) (c : ℤ) : blank (x.scale c) = (blank x).scale c := by
  simp [blank,Word.scale]

theorem blank_sum (f : ℕ → Word) (n : ℕ) :
    blank (Word.sum f n) = Word.sum (fun j ↦ blank (f j)) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Word.sum,blank_plus,ih,Word.sum]

theorem blank_assemble (f : ℕ → ℕ → Word) (i : ℕ) :
    blank (assemble f i) = assemble (fun r t ↦ blank (f r t)) i := by
  simp only [Packed.assemble,blank_neg,blank_plus,blank_scale,blank_sum,apply_ite blank]
  rfl

@[expose] def Y (p : Piece) (k i a : ℕ) := (Dense.columnData p k i a).y

theorem blank_times (x y : Word) : blank (x.times y) = (blank x).times (blank y) := by
  simp [blank,Word.times]

theorem blank_Y (p : Piece) (k i a : ℕ) : blank (Y p k i a) = vector := rfl
theorem blank_J (x : ℤ) : blank (Tidal.pack 320 x) = field := rfl

theorem signature (p : Piece) (k i j a : ℕ) :
    blank (Coupled.dot ((Tidal.tidal p).read i j) (dx (Y p k) i j) a) =
      blank (Coupled.dot (fun _ _ ↦ field) (dx (fun _ _ ↦ vector) i j) 0) := by
  unfold Coupled.dot
  rw [blank_sum,blank_sum]
  congr 1
  funext u
  simp only [Tidal.eval,blank_times,blank_J,dx,apply_ite blank,Word.minus,blank_plus,
    blank_neg,blank_Y]
  rfl

theorem shape_eq (p : Piece) (k i a : ℕ) :
    blank (assemble (fun r t ↦
      (Coupled.actions (Tidal.tidal p).read (Y p k)).read r t a) i) = blank (shape i) := by
  simp only [Tidal.acts,shape,blank_assemble,signature]

theorem sum_code (f : ℕ → Word) (n : ℕ) :
    (Word.sum f n).code = Join.sumTo (fun j ↦ (f j).code) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Word.sum,Word.plus,Join.sumTo,ih]

theorem assemble_code (f : ℕ → ℕ → Word) (i : ℕ) :
    (assemble f i).code = -((f i 4).code * denom +
      Join.sumTo (fun j ↦ (f j 4).code * weight j) 4 +
      Join.sumTo (fun j ↦ if j = i then 0 else (f i j).code * weight j) 4) := by
  simp only [Packed.assemble,Word.neg,Word.plus,sum_code,apply_ite Word.code,
    Word.scale,Word.constant]

theorem replace {x y : Word} (h : blank y = blank x) : {x with code := y.code} = y := by
  change {blank x with code := y.code} = y
  rw [← h]
  rfl

theorem combine_eq (p : Piece) (k : ℕ) :
    (combine (actions (Tidal.tidal p).read (Y p k)).read).read =
      (Shared.assembled (Coupled.actions (Tidal.tidal p).read (Y p k)).read).read := by
  simp only [combine,actions_eq,templates,table_eq,assembled_eq]
  funext i a
  have s := replace (shape_eq p k i a)
  rw [assemble_code] at s
  exact s

theorem column_eq (p : Piece) (v w : Matrix ℤ) (k : ℕ) :
    column p v w (Tidal.tidal p).read k = Dense.column p v w (Tidal.tidal p).read k := by
  simp only [column,Dense.column,grid_eq]
  rw [show (fun i a ↦ (Dense.columnData p k i a).y) = Y p k from rfl,combine_eq]

theorem columns_eq (p : Piece) (v w : Node) : columns p v w = Tidal.columns p v w := by
  simp only [columns,Tidal.columns,table_eq,column_eq]

theorem correct : NextCorrect test := by
  intro p v w left h
  rw [test,columns_eq] at h
  exact Tidal.correct p v w left h

end K47N.Raw
end
