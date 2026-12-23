/-
Copyright (c) 2026. All rights reserved.
-/
module
public import K47N.MaskProof
public import K47N.CoupledProof
public import K47N.Bits
import Mathlib.Tactic.Ring

/-!
# Signed shifts, masks and the direct step test
-/
public section
namespace K47N.Bits
open K47 K47.Packed
set_option exponentiation.threshold 2048

theorem decode_eq (q n : ℕ) (x : ℤ) :
    decode (q+1) (2^q) n x = unpack (2^q) n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [decode,unpack,ih,Int.shiftRight_eq_div_pow,Int.shiftLeft_eq]
    have e : (x + (2:ℤ)^q) / ((2^(q+1):ℕ):ℤ) = high (2^q) x := by
      rw [high,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,pow_succ']
    rw [e]
    have m := Int.emod_add_mul_ediv (x+2^q) (2*2^q)
    congr 1
    rw [low,high,Nat.cast_pow,Nat.cast_ofNat,pow_succ',mul_comm _ (2*2^q)]
    omega

theorem pack_eq (q : ℕ) (l : List ℤ) : pack (q+1) l = Word.prep (2^q) l := by
  induction l with
  | nil => rfl
  | cons z l ih =>
    rw [pack,Word.prep,ih,Int.shiftLeft_eq,pow_succ']
    simp only [Nat.cast_pow,Nat.cast_ofNat]

theorem pack_coarse (l : List ℤ) : pack 320 l = Word.prep small l := pack_eq 319 l
theorem pack_fine (l : List ℤ) : pack 576 l = Word.prep Narrow.radix l := pack_eq 575 l
theorem decode_coarse (n : ℕ) (x : ℤ) :
    decode 112 (2^111) n x = unpack (2^111) n x := decode_eq 111 n x
theorem decode_fine (n : ℕ) (x : ℤ) :
    decode 176 (2^175) n x = unpack (2^175) n x := decode_eq 175 n x

theorem pos_eq (p : Piece) : pos p = p.pos := by
  funext i a
  exact decode_fine ..
theorem var_eq (p : Piece) : var p = p.var := by
  funext k i a
  exact decode_coarse ..
theorem tide_eq (p : Piece) : tide p = p.tide := by
  funext i j a u
  exact decode_coarse ..

theorem tidal_eq (p : Piece) : tidal p = Shared.tidal p := by
  have e : J p = p.J := by
    funext i j a u
    simp only [J,Piece.J,tide_eq,pack_coarse]
  rw [tidal,Shared.tidal,e]

theorem column_eq (p : Piece) (v w : Shared.Matrix ℤ) (T : Shared.Tide) (k : ℕ) :
    column p v w T k = Coupled.column p v w T k := by
  simp only [column,Coupled.column,var_eq,pack_coarse,Mask.variation_eq,Mask.linear_eq]

theorem columns_eq (p : Piece) (v w : Node) : columns p v w = Coupled.columns p v w := by
  rw [columns,Coupled.columns,tidal_eq,
    show column p = Coupled.column p from
      funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ column_eq ..]

theorem x_eq (p : Piece) : X p = Narrow.X p := by
  funext i a
  simp only [X,Narrow.X,pack_fine,pos_eq]
theorem x'_eq (p : Piece) : X' p = Narrow.X' p := by
  funext i a
  simp only [X',Narrow.X',pack_fine,pos_eq]
theorem w_eq (p : Piece) : W p = Narrow.W p := by
  funext i j
  simp only [W,Narrow.W,radial,decode_fine,pack_fine]
theorem w'_eq (p : Piece) : W' p = Narrow.W' p := by
  funext i j
  simp only [W',Narrow.W',radial,decode_fine,pack_fine]

theorem positions_eq (p : Piece) (v w : Node) : positions p v w = Narrow.positions p v w := by
  simp only [positions,Narrow.positions,x_eq,w_eq,pos_eq,pack_fine,Mask.acceleration_eq]

theorem entry_eq : entry = Narrow.entry := by
  funext x s w t j m a u
  simp only [entry,Narrow.entry,pack_fine,Mask.tide_eq]

theorem fields_eq (p : Piece) : fields p = Narrow.fields p := by
  simp only [fields,Narrow.fields,edgeTest,Narrow.edgeTest,entry_eq,x_eq,x'_eq,w_eq,w'_eq,tide_eq]

theorem test_eq (p : Piece) (v w : Node) : test p v w = Coupled.test p v w := by
  rw [test,Coupled.test,positions_eq,fields_eq,columns_eq]

theorem correct : NextCorrect test := by
  intro p v w f h
  rw [test_eq] at h
  exact Coupled.correct p v w f h

end K47N.Bits
end
