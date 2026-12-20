/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Std

/-!
A high-bit test for the absolute values of signed coefficients in base
2^896. Each digit of the bias is nonnegative. One bit of either offset
detects a violation at the first out-of-range digit.
-/

public section
namespace SJSUPacked

@[expose] def base : Nat := 2^896

/-- Evaluation at a positive integer base, with coefficients of either sign. -/
@[expose] def pack (c : List Int) : Int :=
  c.foldr (fun a z => a + z * (base : Int)) 0

@[expose] def ones (r n : Nat) : Nat := (r^(n+1)-1)/(r-1)

/-- For coefficients whose magnitudes are known to be less than base/4,
test both offset encodings for a negative digit. The two offsets use
cap 4^k units in digit k when geom = 4, or a constant cap when geom = 1. -/
@[expose] def lanes (p : Int) (n cap geom : Nat) : Bool :=
  let bias := (cap * ones (base*geom) n : Nat)
  let mask := (base/2) * ones base n
  let left := (bias : Int) + p
  let right := (bias : Int) - p
  decide (0 ≤ left) && decide (0 ≤ right) &&
    (left.toNat &&& mask == 0) && (right.toNat &&& mask == 0)

@[expose] def bound (p : Int) (n bits : Nat) : Bool := lanes p n (2^bits) 4

@[expose] def columns (r : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => 1 + r * columns r n

theorem ones_columns {r : Nat} (hr : 1 < r) (n : Nat) :
    ones r n = columns r (n+1) := by
  have aux (m : Nat) : columns r m * (r-1) + 1 = r^m := by
    induction m with
    | zero => simp [columns]
    | succ m ih =>
      rw [columns, Nat.add_mul, Nat.one_mul, Nat.mul_assoc, Nat.pow_succ]
      have h := Nat.sub_add_cancel (Nat.le_of_lt hr)
      rw [Nat.add_comm (r-1), Nat.add_assoc, h]
      rw [← ih]
      grind
  unfold ones
  rw [← aux (n+1), Nat.add_sub_cancel]
  exact Nat.mul_div_cancel _ (by omega)

private theorem maskLow {z m : Nat}
    (h : z &&& (base/2 + base*m) = 0) : z % base < 2^895 := by
  have hz : z.testBit 895 = false := by
    have H := congrArg (fun x : Nat => x.testBit 895) h
    change (z &&& (base/2 + base*m)).testBit 895 = Nat.testBit 0 895 at H
    have ht : (base/2 + base*m).testBit 895 = true := by
      rw [Nat.add_comm, show base/2 = 2^895 by decide +kernel]
      unfold base
      have exp : (2 : Nat)^895 < 2^896 := by omega
      have l : (895 : Nat) < 896 := by omega
      rw [Nat.testBit_two_pow_mul_add m exp, ite_eq_left l, Nat.testBit_two_pow_self (n := 895)]
    simpa [Nat.testBit_and, ht] using H
  rw [Nat.testBit_eq_decide_div_mod_eq] at hz
  simp only [decide_eq_false_iff_not] at hz
  unfold base
  omega

private theorem peel {a t : Int} {m : Nat}
    (lo : -(2^895) ≤ a) (hi : a < 2^895)
    (pos : 0 ≤ a + (base : Int)*t)
    (mask : (a + (base : Int)*t).toNat &&& (base/2 + base*m) = 0) :
    0 ≤ a ∧ 0 ≤ t ∧ t.toNat &&& m = 0 := by
  have low := maskLow mask
  have sh := congrArg (fun x : Nat => x >>> 896) mask
  rw [Nat.shiftRight_and_distrib] at sh
  simp only [Nat.shiftRight_eq_div_pow] at sh
  have hdiv : (base/2 + base*m)/2^896 = m := by
    unfold base
    omega
  rw [hdiv] at sh
  have ha : 0 ≤ a := by
    unfold base at low pos
    omega
  have ht : 0 ≤ t := by
    unfold base at pos
    omega
  have hq : (a+(base : Int)*t).toNat / 2^896 = t.toNat := by
    unfold base
    omega
  rw [hq] at sh
  have clear (v b : Nat) (he : v = 0/b) : v = 0 := Eq.trans he (Nat.zero_div _)
  exact ⟨ha,ht,clear _ _ sh⟩

@[expose] def threshold : Nat := 2^894

/-- A coarse a priori size condition on the true coefficients and thresholds. -/
@[expose] def fits (c g : Nat) : List Int → Prop
  | [] => True
  | a :: xs => a.natAbs ≤ threshold ∧ c < threshold ∧ fits (c*g) g xs

/-- The intended conclusion, with the cap multiplied by g at each digit. -/
@[expose] def within (c g : Nat) : List Int → Prop
  | [] => True
  | a :: xs => a.natAbs ≤ c ∧ within (c*g) g xs

private theorem removeMasks (xs : List Int) (c g : Nat)
    (coarse : fits c g xs)
    (pos : 0 ≤ ((c*columns (base*g) xs.length : Nat) : Int) + pack xs)
    (neg : 0 ≤ ((c*columns (base*g) xs.length : Nat) : Int) - pack xs)
    (left : (((c*columns (base*g) xs.length : Nat) : Int) + pack xs).toNat &&&
      ((base/2)*columns base xs.length) = 0)
    (right : (((c*columns (base*g) xs.length : Nat) : Int) - pack xs).toNat &&&
      ((base/2)*columns base xs.length) = 0) : within c g xs := by
  induction xs generalizing c with
  | nil => trivial
  | cons a xs ih =>
    obtain ⟨ha,hc,rest⟩ := coarse
    unfold threshold at ha hc
    have hm : (base/2)*columns base (a::xs).length =
        base/2 + base*(base/2 * columns base xs.length) := by
      rw [List.length_cons,columns]
      grind
    have hp : pack (a::xs) = a + pack xs * base := rfl
    have hh : ((c * columns (base*g) (a::xs).length : Nat) : Int) =
        (c : Int) + (base : Int) * ((c*g * columns (base*g) xs.length : Nat) : Int) := by
      rw [List.length_cons, columns]
      simp only [Int.natCast_mul, Int.natCast_add, Int.natCast_one]
      grind
    have l : ((c * columns (base*g) (a::xs).length : Nat) : Int) + pack (a::xs) =
        (c + a) + (base : Int) * (((c*g * columns (base*g) xs.length : Nat) : Int) + pack xs) := by
      rw [hp,hh]
      grind
    have r : ((c * columns (base*g) (a::xs).length : Nat) : Int) - pack (a::xs) =
        (c - a) + (base : Int) * (((c*g * columns (base*g) xs.length : Nat) : Int) - pack xs) := by
      rw [hp,hh]
      grind
    rw [l] at pos left
    rw [r] at neg right
    rw [hm] at left right
    obtain ⟨la,lb,lc⟩ := peel (a := (c : Int)+a) (by omega) (by omega) pos left
    obtain ⟨ra,rb,rc⟩ := peel (a := (c : Int)-a) (by omega) (by omega) neg right
    exact ⟨by omega, ih _ rest lb rb lc rc⟩

/-- Soundness of the high-bit test for signed integer polynomial coefficients.
The caller supplies the coarse bound to preclude carries. -/
theorem lanesSound {xs : List Int} {n cap geom : Nat} (hlen : xs.length = n + 1)
    (hg : 0 < geom) (hs : fits cap geom xs) (ok : lanes (pack xs) n cap geom = true) :
    within cap geom xs := by
  have hb : 1 < base := by unfold base; omega
  have hbg : 1 < base*geom := Nat.lt_of_lt_of_le hb (Nat.le_mul_of_pos_right _ hg)
  unfold lanes at ok
  rw [ones_columns hbg, ones_columns hb, ← hlen] at ok
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ok
  exact removeMasks xs cap geom hs ok.1.1.1 ok.1.1.2 ok.1.2 ok.2

/-- Coefficientwise sum with zeros beyond the supplied degree. -/
@[expose] def plus : List Int → List Int → List Int
  | [], b => b
  | a::xs, [] => a::xs
  | a::xs, b::ys => (a+b) :: plus xs ys

@[expose] def scale (a : Int) (xs : List Int) : List Int := xs.map (fun b => a*b)

/-- Polynomial multiplication with a possible terminal zero. -/
@[expose] def conv : List Int → List Int → List Int
  | [], _ => []
  | a::xs, ys => plus (scale a ys) (0 :: conv xs ys)

theorem pack_cons (x : Int) (xs : List Int) : pack (x::xs) = x + pack xs * base := rfl

theorem pack_plus (xs ys : List Int) : pack (plus xs ys) = pack xs + pack ys := by
  induction xs generalizing ys with
  | nil => simp [plus,pack]
  | cons x xs ih =>
    cases ys with
    | nil => simp [plus,pack]
    | cons y ys =>
      rw [plus,pack_cons,pack_cons,pack_cons,ih]
      grind

theorem pack_scale (a : Int) (xs : List Int) : pack (scale a xs) = a * pack xs := by
  induction xs with
  | nil => simp [scale,pack]
  | cons x xs ih =>
    rw [show scale a (x::xs) = (a*x :: scale a xs) by rfl,pack_cons,pack_cons,ih]
    grind

theorem pack_conv (xs ys : List Int) : pack (conv xs ys) = pack xs * pack ys := by
  induction xs with
  | nil => simp [conv,pack]
  | cons x xs ih =>
    rw [conv,pack_plus,pack_scale,pack_cons,pack_cons,ih]
    grind

/-- A direct use of the packed predicate for checking a convolution residual. -/
theorem convolutionResidual {a b c : List Int} {n cap geom : Nat}
    (hlen : (plus (conv a b) (scale (-1) c)).length = n+1)
    (hg : 0 < geom) (hs : fits cap geom (plus (conv a b) (scale (-1) c)))
    (ok : lanes (pack a * pack b - pack c) n cap geom = true) :
    within cap geom (plus (conv a b) (scale (-1) c)) := by
  apply lanesSound hlen hg hs
  rw [pack_plus,pack_conv,pack_scale]
  rw [show pack a * pack b + (-1) * pack c = pack a * pack b - pack c by grind]
  exact ok

@[expose] def size : List Int → Nat
  | [] => 0
  | a::xs => a.natAbs + size xs

theorem fits_of_size (xs : List Int) {n cap g : Nat} (h : xs.length = n+1)
    (hs : size xs ≤ threshold) (hg : 0 < g) (hc : cap*g^n < threshold) : fits cap g xs := by
  induction xs generalizing cap n with
  | nil => exact True.intro
  | cons a xs ih =>
    rw [size] at hs
    have hu : cap ≤ cap*g^n := Nat.le_mul_of_pos_right _ (Nat.pow_pos hg)
    rw [fits]
    refine ⟨Nat.le_trans (Nat.le_add_right _ _) hs,Nat.lt_of_le_of_lt hu hc,?_⟩
    cases n with
    | zero =>
      have hx : xs = [] := by simpa using h
      rw [hx]
      exact True.intro
    | succ n =>
      apply ih (n := n) (by simpa using h) (Nat.le_trans (Nat.le_add_left _ _) hs)
      rwa [Nat.mul_assoc,← Nat.pow_succ']

end SJSUPacked
