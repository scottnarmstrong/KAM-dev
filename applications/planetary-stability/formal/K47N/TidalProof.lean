/-
Copyright (c) 2026. All rights reserved.
-/
module
public import K47N.Tidal
public import K47N.FrameProof

/-!
# The shared tidal matrices give the same symmetric products
-/
public section
namespace K47N.Tidal
open K47 K47.Log K47.Packed
open K47N.Shared (Matrix grid_eq table_eq assembled_eq)
set_option exponentiation.threshold 2048

theorem pack_ok {q b : ℕ} (width : 2*b = 2^q) (le : 112 ≤ q) (x : ℤ) :
    Covers (pack q x) (Word.prep b (unpack Spread.bound 37 x)) := by
  let f := Spread.digits Spread.bound x
  have raw (i : ℕ) : f i < 2^112 := Spread.bounded (by decide : 2*Spread.bound = 2^112) x i
  have short (i : ℕ) (_ : i < 37) : (Spread.signed Spread.bound f i).natAbs ≤ Spread.bound := by
    have e : f i < 2*Spread.bound := raw i
    unfold Spread.signed
    omega
  rw [Spread.unpack_eq (by decide : 0 < Spread.bound)]
  refine ⟨?_,(Spread.length _ _ _).symm,Spread.digit_bound _ short⟩
  have w : Spread.wide 37 112 q (Spread.input 37 112 x) = Spread.place 37 q f := by
    rw [Spread.input_eq (by decide : 0 < 112)]
    exact Spread.wide_eq le (by decide) (fun i _ ↦ raw i)
  simpa only [pack,w] using (Spread.centered width (by omega) 37 Spread.bound f).symm

theorem eval (p : Piece) (i j a u : ℕ) :
    (tidal p).read i j a u = pack 320 (p.jac (edge i j) (symm a u)) := by
  simp only [tidal,cache,grid_eq]

theorem dominates (p : Piece) (i j a u : ℕ) :
    Covers ((tidal p).read i j a u) (p.J i j a u) := by
  rw [eval]
  exact pack_ok (by decide) (by decide) _

theorem acts (p : Piece) (Y : Matrix Word) :
    (Coupled.actions (tidal p).read Y).read =
      fun i j ↦ Coupled.dot ((tidal p).read i j) (Shared.dx Y i j) := by
  apply Coupled.actions_of
  · intro i j a u
    rw [eval,eval,Symmetric.symm_comm a u]
  · intro i j hi hj
    funext a u
    rw [eval,eval,Symmetric.edge_comm hi hj]

theorem columns_sound (p : Piece) (v w : Node) (h : columns p v w = true) :
    Coupled.columns p v w = true := by
  simp only [columns,table_eq,grid_eq,Dense.column,acts,
    assembled_eq,Mask.variation_eq,Mask.linear_eq] at h
  simp only [Coupled.columns,Shared.tidal,table_eq,grid_eq,Coupled.column,Coupled.actions_eq,
    assembled_eq]
  refine Symmetric.realize fun n hn ↦ Symmetric.realize fun a ha ↦ ?_
  have step := every_at (every_at h n hn) a ha
  have H := Dense.data_eq p (n/4) (n%4) a
  rw [H.connection] at step
  obtain ⟨clock,acc⟩ := Bool.and_eq_true_iff.mp step
  obtain ⟨link,ok⟩ := Bool.and_eq_true_iff.mp clock
  refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨link,H.word.le ok⟩,Covers.le ?_ acc⟩
  apply Covers.minus _ (H.accel.scale _)
  apply Covers.assemble
  intro i j
  apply Covers.sum
  intro u
  exact (dominates p i j a u).times
    (Covers.dx (fun r t ↦ (Dense.data_eq p (n/4) r t).word) i j u)

theorem correct : NextCorrect test := by
  intro p v w left h
  simp only [test,Bits.positions_eq,Bits.fields_eq,Bool.and_eq_true] at h
  refine Coupled.correct p v w left ?_
  simp only [Coupled.test,Bool.and_eq_true]
  exact ⟨⟨⟨Frames.frame_ok _ h.1.1.1,h.1.1.2⟩,h.1.2⟩,columns_sound p v w h.2⟩

end K47N.Tidal
end
