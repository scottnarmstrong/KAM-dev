/-
Copyright (c) 2026. All rights reserved.
-/
module
public import K47N.Mask
public import K47N.DigitsProof
import Mathlib.Tactic.Ring

/-!
# Bound all balanced digits using one nonnegative packed comparison
-/

public section
namespace K47N.Mask
open K47.Packed
set_option exponentiation.threshold 2048

private theorem unsigned {k b a : ℕ} (width : 2*b = 2^k)
    (pa : 0 < a) (ab : a ≤ b) (n v : ℕ)
    (mask : v &&& ((2*a-1) * Digits.ones (2*b) n) = v) :
    mass b n ((v:ℤ) - a * Digits.ones (2*b) n) ≤ n*a := by
  induction n generalizing v with
  | zero => simp [mass]
  | succ n ih =>
    have tb : 1 < 2*b := by omega
    have pb : 0 < 2*b := by omega
    have small : 2*a-1 < 2*b := by omega
    have e : (2*a-1)*Digits.ones (2*b) (n+1) =
        2*a-1 + 2*b*((2*a-1)*Digits.ones (2*b) n) := by
      rw [Digits.ones_next tb,mul_add,mul_one,mul_left_comm]
    rw [e] at mask
    have digit := congrArg (fun z ↦ z%(2*b)) mask
    have tail := congrArg (fun z ↦ z/(2*b)) mask
    change (v &&& _ )%(2*b) = v%(2*b) at digit
    change (v &&& _ )/(2*b) = v/(2*b) at tail
    rw [width,Nat.and_mod_two_pow,← width,Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt small] at digit
    rw [width,Nat.and_div_two_pow,← width,Nat.add_mul_div_left _ _ pb,
      Nat.div_eq_of_lt small,zero_add] at tail
    have bound : v%(2*b) ≤ 2*a-1 := digit ▸ Nat.and_le_right
    let r : ℤ := (v%(2*b):ℕ) - (a:ℤ)
    let q : ℤ := ((v/(2*b):ℕ):ℤ) - a * Digits.ones (2*b) n
    have representation : (v:ℤ) - a * Digits.ones (2*b) (n+1) = r+2*b*q := by
      unfold r q
      rw [Digits.ones_next tb]
      have h := congrArg ((↑) : ℕ → ℤ) (Nat.mod_add_div v (2*b))
      rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat] at h
      rw [Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat]
      calc
        _ = ((v%(2*b):ℕ):ℤ)+2*b*((v/(2*b):ℕ):ℤ) - a*(1+2*b*Digits.ones (2*b) n) :=
          congrArg (fun z : ℤ ↦ z - (a:ℤ)*(1+2*(b:ℤ)*Digits.ones (2*b) n)) h.symm
        _ = _ := by ring
    have p : 0 ≤ r+b := by unfold r; omega
    have l : r+b < 2*(b:ℤ) := by unfold r; omega
    have eq : r+2*b*q+(b:ℤ) = r+b+2*b*q := by ring
    have lo : low b (r+2*b*q) = r := by
      rw [low,eq,Int.add_mul_emod_self_left,Int.emod_eq_of_lt p l,add_sub_cancel_right]
    have hi : high b (r+2*b*q) = q := by
      rw [high,eq,Int.add_mul_ediv_left _ _ (by omega : (2:ℤ)*b ≠ 0),
        Int.ediv_eq_zero_of_lt p l,zero_add]
    rw [representation,mass,lo,hi,Nat.succ_mul,Nat.add_comm (n*a)]
    exact Nat.add_le_add (by unfold r; omega) (ih _ tail)

theorem fits_bound {k b a n : ℕ} {x : ℤ} (width : 2*b = 2^k) (pa : 0 < a) (ab : a ≤ b)
    (h : fits x (a*Digits.ones (2*b) n) ((2*a-1)*Digits.ones (2*b) n) = true) :
    mass b n x ≤ n*a := by
  simp only [fits,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  have H := unsigned width pa ab _ _ h.2
  rw [Int.toNat_of_nonneg h.1,Nat.cast_mul,add_sub_cancel_right] at H
  exact H

theorem sufficient {k l a d m n : ℕ} {w : Word} (hk : 0 < k)
    (h : quick w k l a d m n = true) : Digits.le w k d m n = true := by
  simp only [quick,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨bound,pos⟩,small⟩,len⟩,enough⟩,test⟩ := h
  have width : 2*2^(2*k-1) = 2^(2*k) := by rw [← pow_succ',Nat.sub_add_cancel (by omega)]
  rw [← width] at test
  rw [Digits.le_eq hk]
  simp only [Word.le,Word.size,Bool.and_eq_true,decide_eq_true_eq,len]
  exact ⟨bound,(Nat.mul_le_mul_right n (fits_bound width pos small test)).trans enough⟩

theorem accept_eq {k : ℕ} (h : 0 < k) (w : Word) (l a d m n : ℕ) :
    accept w k l a d m n = Digits.le w k d m n := by
  unfold accept
  by_cases eq : quick w k l a d m n = true
  · rw [eq,sufficient h eq,Bool.true_or]
  · simp [eq]

theorem variation_eq (w : Word) : variation w = Digits.le w 160 coarse 8 1 :=
  accept_eq (by decide : 0 < 160) w _ _ _ _ _

theorem linear_eq (w : Word) :
    linear w = Digits.le w 160 (coarse*coarse*denom) 2 (10^18) :=
  accept_eq (by decide : 0 < 160) w _ _ _ _ _

theorem acceleration_eq (w : Word) :
    acceleration w = Digits.le w 288 (fine*fine*denom) 1 (10^37) :=
  accept_eq (by decide : 0 < 288) w _ _ _ _ _

theorem tide_eq (w : Word) (m j : ℕ) :
    tide w m j = Digits.le w 288 (fine^3) m (if j = 4 then 10^21 else 10^19) := by
  simp only [tide,accept_eq (by decide : 0 < 288)]
  split <;> rfl

end K47N.Mask
end
