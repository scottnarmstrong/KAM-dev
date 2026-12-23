/-
Copyright (c) 2026. All rights reserved.
-/
module
public import K47N.Digits
public import K47.PackedWitness
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Verified parallel evaluation of absolute coefficient sums

Biased digits expose the sign bit. The first mask selects the
nonnegative digits and the second mask keeps their low bits. The
resulting magnitudes are summed as two shorter digits per coefficient.
-/

public section
namespace K47N.Digits
open K47.Packed

private theorem ones_mul {B : ℕ} (h : 1 < B) (n : ℕ) :
    ones B n * (B-1) + 1 = B^n := by
  induction n with
  | zero => simp [ones]
  | succ n ih =>
    have e : B^(n+1)-1 = (1+B*ones B n)*(B-1) := by
      rw [add_mul,one_mul,mul_assoc,pow_succ',← ih,mul_add,mul_one]
      omega
    change (B^(n+1)-1)/(B-1)*(B-1)+1 = _
    rw [e,Nat.mul_div_cancel _ (by omega : 0 < B-1),
      add_mul,one_mul,mul_assoc,pow_succ',← ih,mul_add,mul_one]
    omega

theorem ones_next {B : ℕ} (h : 1 < B) (n : ℕ) :
    ones B (n+1) = 1+B*ones B n := by
  apply Nat.eq_of_mul_eq_mul_right (by omega : 0 < B-1)
  have ih := ones_mul h n
  have H := ones_mul h (n+1)
  rw [pow_succ',← ih,mul_add,mul_one] at H
  rw [add_mul,one_mul,mul_assoc]
  omega

theorem concat {B k a u : ℕ} (h : B = 2^k) (ha : a < B) (hu : u < B) (b v : ℕ) :
    (a+B*b) &&& (u+B*v) = (a &&& u) + B*(b &&& v) := by
  subst B
  have p := Nat.two_pow_pos k
  rw [← Nat.mod_add_div ((a+2^k*b) &&& (u+2^k*v)) (2^k),
    Nat.and_mod_two_pow,Nat.and_div_two_pow,
    Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,
    Nat.add_mul_div_left _ _ p,Nat.add_mul_div_left _ _ p,
    Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hu,
    Nat.div_eq_of_lt ha,Nat.div_eq_of_lt hu,zero_add,zero_add]

private theorem lowmask {b k : ℕ} (h : b = 2^k) (r : ℕ) :
    r &&& (b-1) = r % b := h ▸ Nat.and_two_pow_sub_one_eq_mod r k

private theorem shiftmask {b k r : ℕ} (h : b = 2^k) (hr : r < 2*b) :
    r &&& b = b*(r/b) := by
  have p : 0 < b := h ▸ Nat.two_pow_pos k
  have lt : r/b < 2 := (Nat.div_lt_iff_lt_mul p).mpr hr
  have e := concat h (Nat.mod_lt r p) (Nat.zero_lt_of_lt p) (r/b) 1
  rw [Nat.mod_add_div,mul_one,zero_add,Nat.and_zero,zero_add,Nat.and_one_is_mod,
    Nat.mod_eq_of_lt lt] at e
  exact e

@[expose] def biased (b n : ℕ) (x : ℤ) := ((x + b*ones (2*b) n) % ((2*b)^n:ℕ)).toNat

@[expose] def byte (b : ℕ) (x : ℤ) := ((x+b) % (2*b)).toNat

theorem byte_bounds {b : ℕ} (p : 0 < b) (x : ℤ) :
    byte b x < 2*b ∧ (byte b x : ℤ) - b = low b x := by
  have a := Int.emod_nonneg (x+b) (by omega : (2:ℤ)*b ≠ 0)
  have d := Int.emod_lt_of_pos (x+b) (by omega : (0:ℤ) < 2*b)
  unfold byte low
  constructor <;> omega

private theorem split_mod {a q B M : ℤ} (ha : 0 ≤ a) (lt : a < B) (m : 0 < M) :
    (a + B*q) % (B*M) = a + B*(q%M) := by
  have bp : 0 < B := lt_of_le_of_lt ha lt
  have lo := Int.emod_nonneg q m.ne'
  have hi := Int.emod_lt_of_pos q m
  have h : q%M + 1 ≤ M := by omega
  have e : a+B*q = a+B*(q%M) + (B*M)*(q/M) := by
    rw [mul_assoc,add_assoc,← mul_add,Int.emod_add_mul_ediv]
  rw [e,Int.add_mul_emod_self_left]
  refine Int.emod_eq_of_lt (by exact add_nonneg ha (mul_nonneg bp.le lo)) ?_
  have t := mul_le_mul_of_nonneg_left h bp.le
  rw [mul_add,mul_one] at t
  omega

theorem biased_next {b : ℕ} (p : 0 < b) (n : ℕ) (x : ℤ) :
    biased b (n+1) x = byte b x + 2*b*biased b n (high b x) := by
  unfold biased byte high
  have a := Int.emod_nonneg (x+b) (by omega : (2:ℤ)*b ≠ 0)
  have d := Int.emod_lt_of_pos (x+b) (by omega : (0:ℤ) < 2*b)
  rw [ones_next (by omega : 1 < 2*b),pow_succ']
  push_cast
  let q := (x+b)/(2*b)
  let r := (x+b)%(2*b)
  let z : ℤ := b * (ones (2*b) n : ℤ)
  have e : x + b * (1+(2:ℤ)*b*ones (2*b) n) = r+2*b*(q+z) := by
    rw [mul_add (2*(b:ℤ)),← add_assoc]
    have eq : r + 2*b*q = x+b := Int.emod_add_mul_ediv _ _
    rw [eq]
    dsimp [z]
    ring
  have mp : 0 < ((2:ℤ)*b)^n := pow_pos (by omega) _
  rw [e,split_mod a d mp]
  have pos := Int.emod_nonneg (q+z) mp.ne'
  have np := mul_nonneg (by omega : (0:ℤ) ≤ 2*b) pos
  rw [Int.toNat_add a np]
  congr 1
  apply Int.ofNat_inj.mp
  rw [Int.toNat_of_nonneg np,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,Int.toNat_of_nonneg pos]

private def mags (b : ℕ) : ℕ → ℤ → ℕ
  | 0, _ => 0
  | n+1, x => (low b x).natAbs + 2*b*mags b n (high b x)

private theorem sign_digit {b k : ℕ} (h : b = 2^k) (x : ℤ) :
    let r := byte b x
    r/b*(b-1) < 2*b ∧
    2*(r &&& (r/b*(b-1))) + b = r + (low b x).natAbs := by
  dsimp only
  have p : 0 < b := h ▸ Nat.two_pow_pos k
  obtain ⟨lt,e⟩ := byte_bounds p x
  by_cases small : byte b x < b
  · rw [Nat.div_eq_of_lt small,zero_mul,Nat.and_zero]
    omega
  · have eq : byte b x / b = 1 := by
      have u := (Nat.div_lt_iff_lt_mul p).mpr lt
      have l := (Nat.le_div_iff_mul_le p).mpr
        (by omega : 1*b ≤ byte b x)
      omega
    rw [eq,one_mul,lowmask h]
    have repr := Nat.mod_add_div (byte b x) b
    rw [eq,mul_one] at repr
    omega

private theorem signs {b k : ℕ} (h : b = 2^k) (n : ℕ) (x : ℤ) :
    let v := biased b n x
    let m := b*ones (2*b) n
    ∃ f, v &&& m = b*f ∧ 2*(v &&& (f*(b-1)))+m = v + mags b n x := by
  dsimp only
  have p : 0 < b := h ▸ Nat.two_pow_pos k
  have hb : 2*b = 2^(k+1) := by rw [pow_succ',h]
  induction n generalizing x with
  | zero =>
    refine ⟨0,?_⟩
    simp [biased,ones,mags]
  | succ n ih =>
    obtain ⟨f,eq,mag⟩ := ih (high b x)
    refine ⟨byte b x / b + 2*b*f,?_⟩
    have e : b*ones (2*b) (n+1) = b+2*b*(b*ones (2*b) n) := by
      rw [ones_next (by omega : 1 < 2*b)]
      ring
    have g : (byte b x / b + 2*b*f)*(b-1) =
        byte b x/b*(b-1)+2*b*(f*(b-1)) := by rw [add_mul,mul_assoc (2*b)]
    obtain ⟨lt,_⟩ := byte_bounds p x
    obtain ⟨small,first⟩ := sign_digit h x
    rw [biased_next p,e,g,concat hb lt (by omega : b < 2*b),
      concat hb lt small,shiftmask h lt,eq,mags]
    constructor
    · ring
    · have step := congrArg (fun z ↦ 2*b*z) mag
      rw [mul_add,mul_add,mul_left_comm (2*b)] at step
      rw [mul_add]
      omega

private theorem unsigned_eq {b k : ℕ} (h : b = 2^k) (n : ℕ) (x : ℤ) :
    unsigned b n x = mags b n x := by
  have p : 0 < b := h ▸ Nat.two_pow_pos k
  obtain ⟨f,eq,e⟩ := signs h n x
  unfold unsigned
  dsimp only
  change 2*(biased b n x &&&
    ((biased b n x &&& (b*ones (2*b) n))/b*(b-1)))+b*ones (2*b) n - biased b n x = _
  rw [eq,Nat.mul_div_cancel_left _ p,e,Nat.add_sub_cancel_left]

private def loPart (c n z : ℕ) := z &&& (ones (c*c) n * (c-1))
private def hiPart (c n z : ℕ) := (z-loPart c n z)/c

private theorem next_parts {c k d : ℕ} (h : c = 2^k) (p : 1 < c) (lt : d < c*c)
    (n z : ℕ) (nz : z = loPart c n z + c*hiPart c n z) :
    let a := d+c*c*z
    loPart c (n+1) a = d%c+c*c*loPart c n z ∧
    hiPart c (n+1) a = d/c+c*c*hiPart c n z ∧
    a = loPart c (n+1) a + c*hiPart c (n+1) a := by
  dsimp only
  have large : c < c*c := by nlinarith
  have lo : loPart c (n+1) (d+c*c*z) = d%c+c*c*loPart c n z := by
    have e : ones (c*c) (n+1)*(c-1) = c-1+c*c*(ones (c*c) n*(c-1)) := by
      rw [ones_next (by omega : 1 < c*c),add_mul,one_mul,mul_assoc]
    unfold loPart
    rw [e,concat (by rw [h,pow_add] : c*c = 2^(k+k)) lt (by omega : c-1 < c*c),lowmask h]
  refine ⟨lo,?_⟩
  have add : d%c + c*c*loPart c n z + c*(d/c+c*c*hiPart c n z) = d+c*c*z := by
    calc
      _ = (d%c+c*(d/c)) + c*c*(loPart c n z + c*hiPart c n z) := by ring
      _ = _ := by rw [Nat.mod_add_div,← nz]
  have hi : hiPart c (n+1) (d+c*c*z) = d/c+c*c*hiPart c n z := by
    unfold hiPart
    rw [lo]
    conv_lhs =>
      arg 1
      lhs
      rw [← add]
    rw [Nat.add_sub_cancel_left,Nat.mul_div_cancel_left _ (by omega : 0 < c)]
    rfl
  rw [hi,lo]
  exact ⟨rfl,add.symm⟩

private theorem no_carry {n c d a : ℕ} (p : 1 < c) (lt : n+1 < c)
    (hd : d < c) (ha : a%(c*c-1) ≤ n*(c-1)) :
    let r := (d+c*c*a)%(c*c-1)
    r = d + a%(c*c-1) ∧ r ≤ (n+1)*(c-1) := by
  have base : c*c-1 + 1 = c*c := Nat.sub_add_cancel (by nlinarith)
  have bound : d+a%(c*c-1) ≤ (n+1)*(c-1) := by
    rw [add_mul,one_mul]
    omega
  have total : (n+1)*(c-1) < c*c-1 := by
    have l := Nat.mul_lt_mul_of_pos_right lt (by omega : 0 < c-1)
    rw [Nat.mul_sub c c 1,mul_one] at l
    omega
  have e : d+c*c*a = d+a+(c*c-1)*a := by
    rw [add_assoc,add_comm a,← Nat.succ_mul,Nat.succ_eq_add_one,base]
  dsimp only
  rw [e,Nat.add_mul_mod_self_left,← Nat.add_mod_mod,
    Nat.mod_eq_of_lt (lt_of_le_of_lt bound total)]
  exact ⟨rfl,bound⟩

private theorem parts {c k b n : ℕ} (h : c = 2^k) (p : 1 < c) (hb : 2*b = c*c)
    (lt : n < c) (x : ℤ) :
    let z := mags b n x
    let l := loPart c n z
    let u := hiPart c n z
    z = l + c*u ∧ l%(c*c-1) ≤ n*(c-1) ∧ u%(c*c-1) ≤ n*(c-1) ∧
      l%(c*c-1) + c*(u%(c*c-1)) = mass b n x := by
  dsimp only
  induction n generalizing x with
  | zero => simp [mags,mass,loPart,hiPart]
  | succ n ih =>
    have pb : 0 < b := by nlinarith
    obtain ⟨r,e⟩ := byte_bounds pb x
    have small : (low b x).natAbs < c*c := by omega
    obtain ⟨nz,la,ua,total⟩ := ih (by omega) (high b x)
    obtain ⟨lo,hi,add⟩ := next_parts h p small n _ nz
    obtain ⟨lr,low_bound⟩ := no_carry p lt (Nat.mod_lt (low b x).natAbs (by omega : 0 < c)) la
    obtain ⟨ur,hi_bound⟩ := no_carry p lt
      ((Nat.div_lt_iff_lt_mul (by omega : 0 < c)).mpr small) ua
    rw [mags,hb,mass]
    refine ⟨add,?_,?_,?_⟩
    · rw [lo]
      exact low_bound
    · rw [hi]
      exact hi_bound
    · rw [lo,hi,lr,ur,mul_add,← total]
      rw [add_add_add_comm,Nat.mod_add_div]

theorem measure_eq {k : ℕ} (hk : 0 < k) (n : ℕ) (x : ℤ) :
    measure k n x = mass (2^(2*k-1)) n x := by
  unfold measure
  dsimp only
  split
  · rename_i h
    have hp : 1 < 2^k := Nat.one_lt_two_pow (by omega)
    have hb : 2*2^(2*k-1) = 2^k*2^k := by
      rw [← pow_succ',← pow_add,show 2*k-1+1 = k+k by omega]
    rw [unsigned_eq rfl]
    exact (parts rfl hp hb h x).2.2.2
  · rfl

theorem size_eq {k : ℕ} (h : 0 < k) (w : Word) :
    size k w = w.size (2^(2*k-1)) := measure_eq h _ _

theorem lower_eq {k : ℕ} (h : 0 < k) (w : Word) :
    lower k w = w.lower (2^(2*k-1)) := by
  simp only [lower,size_eq h,Word.lower]

theorem le_eq {k : ℕ} (h : 0 < k) (w : Word) (d m n : ℕ) :
    le w k d m n = w.le (2^(2*k-1)) d m n := by
  simp only [le,Word.le,size_eq h]

end K47N.Digits
end
