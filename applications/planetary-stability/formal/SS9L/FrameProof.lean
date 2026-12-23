/-
Copyright (c) 2026. All rights reserved.
-/
module
public import SS9L.Frames
public import SS9L.DenseProof
public import SS9L.PackedTail
import Mathlib.Tactic.Ring

/-!
# Exactness of the packed matrix multiplication

The residual is encoded as a signed base-2^320 expansion. Even if every
128-bit field is extreme, no digit can reach the limit for signed decoding.
-/
@[expose] public section
namespace SS9L.Frames
set_option exponentiation.threshold 8192
open SS9 SS9.Bands SS9.Wide SS9L.Shared

def field (x : ℕ) (i : ℕ) := x / 2^(128*i) % 2^128

theorem reconstruct (n x : ℕ) :
    Spread.place n 128 (field x) = x % 2^(128*n) := by
  induction n with
  | zero => simp [Spread.place_zero,Nat.mod_one]
  | succ n ih =>
    change Spread.place n 128 (field x) + field x n * 2^(128*n) = _
    rw [ih,Nat.mul_succ,pow_add,Nat.mod_mul,Nat.mul_comm (field x n)]
    rfl

theorem expand (n : ℕ) (f : ℕ → ℕ) :
    (Spread.place n 320 f : ℤ) =
    ∑ i ∈ Finset.range n, (f i:ℤ) * (2*(2^(319:ℕ):ℕ):ℤ)^i := by
  induction n with
  | zero => simp [Spread.place_zero]
  | succ n ih =>
    change ((Spread.place n 320 f + f n * 2^(320*n):ℕ):ℤ) = _
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,ih,Finset.sum_range_succ,pow_mul]
    rw [show (2:ℤ)^320 = 2*(2^(319:ℕ):ℕ) by decide]

theorem row_eq (v : Join.Rows) (i : ℕ) :
    row (v i) = encode (2^319) 54 (Join.elem v i) := by
  have small : ∀ j < 54, field (v i) j < 2^128 := fun _ _ ↦ Nat.mod_lt _ (by decide)
  rw [row,← reconstruct,Spread.wide_eq (by decide) (by decide) small,
      Spread.baseline_eq (by decide),expand,expand,← Finset.sum_sub_distrib]
  unfold encode
  apply Finset.sum_congr rfl
  intro j _
  rw [← sub_mul]
  rfl

theorem elem_le (v : Join.Rows) (i k : ℕ) : (Join.elem v i k).natAbs ≤ Join.bias := by
  have size := Nat.mod_lt (v i / 2^(128*k)) (by decide : 0 < 2^128)
  unfold Join.elem Join.bias
  omega

theorem norm_eq (f : ℕ → ℤ) (small : ∀ j, (f j).natAbs < 2^319) :
    norm (encode (2^319) 54 f) = Join.sumTo (fun j ↦ (f j).natAbs) 54 := by
  rw [norm,Digits.measure_eq (by decide),mass_exact f small,Join.sumTo_range,Nat.cast_sum]

theorem size_eq (v : Join.Rows) (i : ℕ) : norm (row (v i)) = Join.size v i := by
  rw [row_eq,norm_eq _ (fun j ↦ lt_of_le_of_lt (elem_le v i j) (by decide))]
  rfl

def delta (i j : ℕ) : ℤ := if i = j then (coarse:ℤ)^2 else 0
def residual (v : Node) (i j : ℕ) := delta i j - Join.product v.inverse v.frame i j

theorem small (v : Node) (i j : ℕ) : (residual v i j).natAbs < 2^319 := by
  have bounded : (Join.product v.inverse v.frame i j).natAbs ≤ 54*(Join.bias*Join.bias) := by
    rw [Join.product,Join.sumTo_range]
    refine le_trans (Int.natAbs_sum_le _ _) ?_
    have h := Finset.sum_le_card_nsmul (Finset.range 54)
      (fun k ↦ (Join.elem v.inverse i k * Join.elem v.frame k j).natAbs)
      (Join.bias*Join.bias) (fun k _ ↦ by
        rw [Int.natAbs_mul]
        exact Nat.mul_le_mul (elem_le _ _ _) (elem_le _ _ _))
    simpa only [Finset.card_range,smul_eq_mul] using h
  have d : (delta i j).natAbs ≤ 2^192 := by unfold delta; split <;> decide
  unfold residual
  exact lt_of_le_of_lt (Int.natAbs_sub_le _ _)
    (lt_of_le_of_lt (Nat.add_le_add d bounded) (by decide))

theorem diag_eq {i : ℕ} (hi : i < 54) :
    encode (2^319) 54 (delta i) = (coarse:ℤ)^2 * 2^(320*i) := by
  rw [encode,pow_mul]
  simp only [delta,ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_range,hi,ite_true]
  rw [show (2:ℤ)^320 = 2*(2^(319:ℕ):ℕ) by decide]

theorem product_eq (v : Node) (i : ℕ) :
    Join.sumTo (fun k ↦ Join.elem v.inverse i k * row (v.frame k)) 54 =
      encode (2^319) 54 (Join.product v.inverse v.frame i) := by
  simp only [Join.product,Join.sumTo_range,row_eq,encode,Finset.sum_mul,Finset.mul_sum,mul_assoc]
  rw [Finset.sum_comm]

theorem error_eq (v : Node) {i : ℕ} (hi : i < 54) :
    rowError v.inverse (fun k ↦ row (v.frame k)) i = frameError v i := by
  have sub : encode (2^319) 54 (delta i) -
      encode (2^319) 54 (Join.product v.inverse v.frame i) =
      encode (2^319) 54 (residual v i) := by
    simp only [encode,residual,sub_mul,Finset.sum_sub_distrib]
  rw [rowError,← diag_eq hi,product_eq,sub,norm_eq _ (small v i)]
  rfl

theorem frame_ok (v : Node) (h : frame v = true) : Shared.frame v = true := by
  rw [Shared.frame_eq]
  apply every_of
  intro i hi
  simp only [frame,table_eq] at h
  have ok := every_at h i hi
  simpa only [size_eq,error_eq v hi,frameRow] using ok

theorem correct : NextCorrect test := by
  intro p v w l h
  simp only [test,Bool.and_eq_true] at h
  apply Dense.correct p v w l
  simp only [Dense.test,Bool.and_eq_true]
  exact ⟨⟨⟨frame_ok _ h.1.1.1,h.1.1.2⟩,h.1.2⟩,h.2⟩

end SS9L.Frames
end
