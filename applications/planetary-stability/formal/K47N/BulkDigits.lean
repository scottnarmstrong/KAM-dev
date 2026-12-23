/-
Copyright (c) 2026. All rights reserved.
-/
module
public import K47N.Bulk
public import K47N.RawProof
import Mathlib.Tactic.Ring

/-!
# Signed position and force digits and their first derivatives
-/
public section
namespace K47N.Bulk
open K47.Packed
open K47N.Spread (place offset layout series_congr layout_congr layout_add weighted
  build shift signed digit_bound digits_zero)
set_option exponentiation.threshold 2048

theorem wide_eq {n : ℕ} {f : ℕ → ℕ} (len : n ≤ 128) (lt : ∀ i < n, f i < 2^176) :
    wide n (place n 176 f) = place n 576 f := by
  have first : place n 176 f = layout n (offset 176 576 (64*2)) f := by
    apply series_congr
    intro i hi
    simp [offset,Nat.div_eq_of_lt (show i < 64*2 by omega)]
  have last : offset 176 576 1 = fun i ↦ 576*i := by
    funext i
    unfold offset
    omega
  rw [first,wide,Spread.wide]
  simp only [Spread.move_eq 576 64 lt,Spread.move_eq 576 32 lt,Spread.move_eq 576 16 lt,
    Spread.move_eq 576 8 lt,Spread.move_eq 576 4 lt,Spread.move_eq 576 2 lt,
    Spread.move_eq 576 1 lt,last]
  rfl

theorem moment_eq {n : ℕ} {f : ℕ → ℕ} (len : n ≤ 128) (lt : ∀ i < n, f i < 2^576) :
    moment n (place n 576 f) = place n 576 (weighted f) := by
  simp only [moment,Spread.moment,Spread.weight_eq _ lt]
  unfold place
  simp only [layout_add]
  apply layout_congr
  intro i hi
  simp only [weighted,← add_mul]
  congr 1
  omega

theorem down (n : ℕ) (f : ℕ → ℕ) :
    place (n+1) 576 (weighted f) >>> 576 = place n 576 (shift (weighted f)) := by
  rw [Spread.place_div (by simp [weighted] : weighted f 0 < 2^576)]

theorem scale_eq (n : ℕ) : scale n = place n 576 (weighted (fun _ ↦ bias)) := by
  simp only [scale,place,layout,weighted,Nat.shiftLeft_eq,mul_assoc]

theorem speed_eq (n : ℕ) (f : ℕ → ℕ) :
    (Word.prep Narrow.radix (deriv 1 (build (n+1) (signed bias f)))).code =
      ((place (n+1) 576 (weighted f) >>> 576 : ℕ) : ℤ) - ((scale (n+1) >>> 576) : ℕ) := by
  rw [scale_eq,down,down,Spread.deriv_eq]
  have code := Spread.packed (by decide : 2*Narrow.radix = 2^576) n
    (shift (weighted f)) (shift (weighted (fun _ ↦ bias))) 1
  rw [Nat.cast_one,mul_one] at code
  rw [← code]
  congr 2
  apply Spread.build_congr
  intro i _
  simp only [shift,weighted,signed,Nat.cast_mul]
  ring

theorem read_ok {n : ℕ} (len : n+1 ≤ 128) (x : ℤ) :
    Covers (read (n+1) x).value (Word.prep Narrow.radix (unpack bias (n+1) x)) ∧
    Covers (read (n+1) x).slope (Word.prep Narrow.radix (deriv 1 (unpack bias (n+1) x))) := by
  let f := Spread.digits bias x
  have raw (i : ℕ) : f i < 2^176 := Spread.bounded (by decide : 2*bias = 2^176) x i
  have short (i : ℕ) (_ : i < n+1) : (signed bias f i).natAbs ≤ bias := by
    have e : f i < 2*bias := raw i
    unfold signed
    omega
  have dsmall (i : ℕ) (hi : i < n) :
      (signed bias f (i+1)*(i+1:ℕ)*(1:ℕ)).natAbs ≤ bias*(n+1) := by
    simp only [Nat.cast_one,mul_one,Int.natAbs_mul,Int.natAbs_natCast]
    exact Nat.mul_le_mul (short _ (by omega)) (by omega)
  have w : wide (n+1) (Spread.input (n+1) 176 x) = place (n+1) 576 f := by
    rw [Spread.input_eq (by decide : 0 < 176)]
    exact wide_eq len fun i _ ↦ raw i
  have m := moment_eq (f := f) len fun i _ ↦ (raw i).trans (by decide)
  rw [Spread.unpack_eq (by decide : 0 < bias)]
  simp only [read,w,m]
  refine ⟨⟨?_,(Spread.length _ _ _).symm,digit_bound _ short⟩,
    ⟨(speed_eq n f).symm,?_,?_⟩⟩
  · exact (Spread.centered (by decide : 2*Narrow.radix = 2^576) (by decide) (n+1) bias f).symm
  · rw [Spread.deriv_eq,Spread.length]
    rfl
  · rw [Spread.deriv_eq]
    exact digit_bound _ dsmall

end K47N.Bulk
end
