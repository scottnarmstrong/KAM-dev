/-
Copyright (c) 2026. All rights reserved.
-/
module
public import K47N.Moments
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Comparing packed moments with the original coefficient lists
-/

@[expose] public section
namespace K47N.Spread
open K47.Packed

def build : ℕ → (ℕ → ℤ) → List ℤ
  | 0, _ => []
  | n+1, f => f 0 :: build n (fun i ↦ f (i+1))

def signed (b : ℕ) (f : ℕ → ℕ) (i : ℕ) : ℤ := f i - (b:ℤ)

theorem unpack_eq {b : ℕ} (p : 0 < b) (n : ℕ) (x : ℤ) :
    unpack b n x = build n (signed b (digits b x)) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [unpack,build,ih]
    rw [← digits_zero p]
    rfl

theorem build_congr {f g : ℕ → ℤ} {n : ℕ} (h : ∀ i < n, f i = g i) :
    build n f = build n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    rw [build,build,h 0 (by omega)]
    exact congrArg (List.cons _) (ih fun i hi ↦ h (i+1) (by omega))

theorem weights_eq (j k n : ℕ) (f : ℕ → ℤ) :
    weights j k (build n f) = build n (fun i ↦ f i*(k+i:ℕ)*j) := by
  induction n generalizing k f with
  | zero => rfl
  | succ n ih =>
    rw [build,weights,ih,build]
    simp only [Nat.add_zero,show ∀ i, k+1+i = k+(i+1) by intro i;omega]

theorem deriv_eq (j n : ℕ) (f : ℕ → ℤ) :
    deriv j (build (n+1) f) = build n (fun i ↦ f (i+1)*(i+1:ℕ)*j) := by
  rw [build,deriv,weights_eq]
  exact build_congr fun i _ ↦ by rw [Nat.add_comm 1]

theorem second_deriv (j n : ℕ) (f : ℕ → ℤ) :
    deriv j (deriv j (build (n+2) f)) =
      build n (fun i ↦ f (i+2)*(i+2:ℕ)*(i+1:ℕ)*(j*j:ℕ)) := by
  rw [deriv_eq,deriv_eq]
  apply build_congr
  intro i _
  rw [Nat.cast_mul]
  ring

theorem length (b n : ℕ) (f : ℕ → ℤ) : (Word.prep b (build n f)).length = n := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => rw [build,Word.prep];exact congrArg Nat.succ (ih _)

theorem digit_bound {f : ℕ → ℤ} {n b : ℕ} (radix : ℕ) (h : ∀ i < n, (f i).natAbs ≤ b) :
    (Word.prep radix (build n f)).bound ≤ b := by
  induction n generalizing f with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rw [build,Word.prep]
    exact max_le (h _ (by omega)) (ih fun i hi ↦ h (i+1) (by omega))

theorem ddl_bound {f : ℕ → ℤ} {n b : ℕ} (radix j : ℕ)
    (h : ∀ i < n+2, (f i).natAbs ≤ b) :
    (Word.prep radix (deriv j (deriv j (build (n+2) f)))).bound ≤ b*((n+2)*j)^2 := by
  rw [second_deriv]
  apply digit_bound
  intro i hi
  simp only [Int.natAbs_mul,Int.natAbs_natCast]
  have u := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (h (i+2) (by omega))
    (by omega : i+2 ≤ n+2)) (by omega : i+1 ≤ n+2)) (le_refl (j*j))
  exact u.trans_eq (by ring)

theorem packed {b q : ℕ} (e : 2*b = 2^q) (n : ℕ) (f g : ℕ → ℕ) (c : ℕ) :
    (Word.prep b (build n (fun i ↦ ((f i:ℤ)-g i)*c))).code =
      ((place n q f:ℤ) - place n q g)*c := by
  induction n generalizing f g with
  | zero => simp [build,Word.prep,place_zero]
  | succ n ih =>
    simp only [build,Word.prep,place_next,Nat.cast_add,Nat.cast_mul]
    unfold shift
    rw [ih _ _]
    rw [← e,Nat.cast_mul,Nat.cast_ofNat]
    ring

theorem centered {b q : ℕ} (e : 2*b = 2^q) (hp : 0 < q)
    (n a : ℕ) (f : ℕ → ℕ) :
    (Word.prep b (build n (signed a f))).code = (place n q f:ℤ) - baseline n q a := by
  unfold signed
  simpa only [Nat.cast_one,mul_one,baseline_eq hp] using
    packed e n f (fun _ ↦ a) 1

theorem ddl_code {b q : ℕ} (e : 2*b = 2^q) (n a j : ℕ) (f : ℕ → ℕ) :
    (Word.prep b (deriv j (deriv j (build (n+2) (signed a f))))).code =
      (((place (n+2) q (second f) >>> (q+q):ℕ):ℤ) -
        ((adjust (n+2) q a >>> (q+q):ℕ):ℤ))*(j*j:ℕ) := by
  rw [adjust_eq,second_down,second_down,second_deriv,← packed e]
  congr 2
  apply build_congr
  intro i _
  simp only [shift,second,signed,Nat.cast_mul,show i+2-1 = i+1 by omega]
  ring

theorem total_eq (n : ℕ) (f g : ℕ → ℕ) (c : ℕ) :
    total (build n (fun i ↦ ((f i:ℤ)-g i)*c)) =
      ((series f n:ℤ)-series g n)*c := by
  induction n generalizing f g with
  | zero => simp [series,build,total]
  | succ n ih =>
    rw [build,total,series_succ f,series_succ g,ih (fun i ↦ f (i+1)) (fun i ↦ g (i+1))]
    simp only [Nat.cast_add]
    ring

theorem total_signed (n a : ℕ) (f : ℕ → ℕ) :
    total (build n (signed a f)) = (series f n:ℤ)-series (fun _ ↦ a) n := by
  unfold signed
  simpa only [Nat.cast_one,mul_one] using total_eq n f (fun _ ↦ a) 1

theorem total_speed (n a j : ℕ) (f : ℕ → ℕ) :
    total (deriv j (build (n+1) (signed a f))) =
      ((series (weighted f) (n+1):ℤ)-series (weighted (fun _ ↦ a)) (n+1))*j := by
  rw [deriv_eq,series_succ (weighted f),series_succ (weighted (fun _ ↦ a))]
  have z (g : ℕ → ℕ) : weighted g 0 = 0 := by simp [weighted]
  rw [z,z,zero_add,zero_add,← total_eq]
  apply congrArg total
  apply build_congr
  intro i _
  simp only [signed,weighted,Nat.cast_mul]
  ring

theorem series_bound {f : ℕ → ℕ} {n b : ℕ} (h : ∀ i < n, f i ≤ b) :
    series f n ≤ n*b := by
  induction n with
  | zero => simp [series]
  | succ n ih =>
    rw [series,Nat.succ_mul]
    exact Nat.add_le_add (ih (fun i hi ↦ h i (by omega))) (h n (by omega))

end K47N.Spread
end
