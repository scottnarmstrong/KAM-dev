/-
Copyright (c) 2026. All rights reserved.
-/
module
public import K47N.Spread
public import K47N.DigitsProof
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Relocating disjoint runs of bits in parallel

For each group width the lower digits remain at their old offsets.
The mask selects precisely the upper half of every group. The proof
uses the offset function, so it also covers a partial last group.
-/

@[expose] public section
namespace K47N.Spread

theorem series_congr {f g : ℕ → ℕ} {n : ℕ} (h : ∀ i < n, f i = g i) :
    series f n = series g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [series,series,ih (fun i hi ↦ h i (by omega)),h n (by omega)]

theorem series_add (f g : ℕ → ℕ) (n : ℕ) :
    series (fun i ↦ f i + g i) n = series f n + series g n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [series,series,series,ih];omega

theorem series_mul (f : ℕ → ℕ) (n c : ℕ) :
    series f n * c = series (fun i ↦ f i * c) n := by
  induction n with
  | zero => simp [series]
  | succ n ih => rw [series,series,add_mul,ih]

theorem series_succ (f : ℕ → ℕ) (n : ℕ) :
    series f (n+1) = f 0 + series (fun i ↦ f (i+1)) n := by
  induction n with
  | zero => simp [series]
  | succ n ih => rw [series,ih,series,add_assoc]

def layout (n : ℕ) (pos f : ℕ → ℕ) := series (fun i ↦ f i * 2^pos i) n
def place (n q : ℕ) := layout n (fun i ↦ q*i)

theorem layout_add (n : ℕ) (pos f g : ℕ → ℕ) :
    layout n pos f + layout n pos g = layout n pos (fun i ↦ f i + g i) := by
  simp only [layout,add_mul,series_add]

theorem layout_mul (n : ℕ) (pos f : ℕ → ℕ) (c : ℕ) :
    layout n pos f * c = layout n pos (fun i ↦ f i * c) := by
  simp only [layout,series_mul,mul_right_comm _ c]

theorem layout_congr {n : ℕ} {pos f g : ℕ → ℕ} (h : ∀ i < n, f i = g i) :
    layout n pos f = layout n pos g :=
  series_congr fun i hi ↦ by rw [h i hi]

theorem layout_bound {n p : ℕ} {pos f : ℕ → ℕ}
    (spacing : ∀ i, p + pos i ≤ pos (i+1)) (h : ∀ i < n, f i < 2^p) :
    layout n pos f < 2^pos n := by
  induction n with
  | zero => exact Nat.two_pow_pos _
  | succ n ih =>
    change layout n pos f + f n * 2^pos n < _
    have prev := ih (fun i hi ↦ h i (by omega))
    calc
      _ < 2^pos n + f n*2^pos n := Nat.add_lt_add_right prev _
      _ = (f n+1)*2^pos n := by rw [add_mul,one_mul,add_comm]
      _ ≤ 2^p * 2^pos n := Nat.mul_le_mul_right _ (h n (by omega))
      _ ≤ _ := by rw [← pow_add];exact Nat.pow_le_pow_right (by decide) (spacing n)

theorem layout_and {n p : ℕ} {pos f g : ℕ → ℕ}
    (spacing : ∀ i, p + pos i ≤ pos (i+1)) (h : ∀ i < n, f i < 2^p)
    (k : ∀ i < n, g i < 2^p) :
    layout n pos f &&& layout n pos g = layout n pos (fun i ↦ f i &&& g i) := by
  induction n with
  | zero => simp [layout,series]
  | succ n ih =>
    have u : ∀ i < n, f i < 2^p := fun i hi ↦ h i (by omega)
    have v : ∀ i < n, g i < 2^p := fun i hi ↦ k i (by omega)
    change (layout n pos f + f n * 2^pos n) &&& (layout n pos g + g n * 2^pos n) =
      layout n pos (fun i ↦ f i &&& g i) + (f n &&& g n)*2^pos n
    rw [mul_comm (f n),mul_comm (g n),
      Digits.concat rfl (layout_bound spacing u) (layout_bound spacing v),ih u v,mul_comm (2^pos n)]

theorem spacing (p q d i : ℕ) : p + offset p q d i ≤ offset p q d (i+1) := by
  unfold offset
  have t := Nat.mul_le_mul_left (q-p)
    (Nat.mul_le_mul_right d (Nat.div_le_div_right (c := d) (show i ≤ i+1 by omega)))
  rw [mul_add,mul_one]
  omega

def select (d : ℕ) (f : ℕ → ℕ) (i : ℕ) := if i/d%2 = 1 then f i else 0

theorem pick {n p : ℕ} {pos f : ℕ → ℕ} (d : ℕ)
    (spacing : ∀ i, p + pos i ≤ pos (i+1)) (h : ∀ i < n, f i < 2^p) :
    layout n pos f &&&
      series (fun i ↦ if i/d%2 = 1 then (2^p-1) <<< pos i else 0) n =
      layout n pos (select d f) := by
  let g := select d (fun _ ↦ 2^p-1)
  have gs : ∀ i < n, g i < 2^p := by
    intro i _
    have := Nat.two_pow_pos p
    simp only [g,select]
    split <;> omega
  have ident : series (fun i ↦ if i/d%2 = 1 then (2^p-1) <<< pos i else 0) n =
      layout n pos g := by
    apply series_congr
    intro i _
    simp only [g,select,Nat.shiftLeft_eq]
    split <;> simp
  rw [ident,layout_and spacing h gs]
  apply layout_congr
  intro i hi
  unfold g select
  split
  · rw [Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt (h i hi)]
  · simp

theorem offset_double (p q d i : ℕ) :
    offset p q d i = offset p q (d*2) i + ((q-p)*d)*(i/d%2) := by
  unfold offset
  have e : i/d = 2*(i/(d*2)) + i/d%2 := by rw [← Nat.div_div_eq_div_mul,Nat.div_add_mod]
  conv_lhs =>
    arg 2
    arg 2
    lhs
    rw [e]
  ring

theorem move_eq {n p : ℕ} (q d : ℕ) {f : ℕ → ℕ} (h : ∀ i < n, f i < 2^p) :
    move n p q d (layout n (offset p q (d*2)) f) = layout n (offset p q d) f := by
  let s := offset p q (d*2)
  have e := pick d (spacing p q (d*2)) h
  have le : layout n s (select d f) ≤ layout n s f := by
    rw [← e]
    exact Nat.and_le_left
  unfold move band
  simp only [e]
  rw [Nat.shiftLeft_eq]
  have add : layout n s f + layout n s (select d f)*2^((q-p)*d) =
      layout n (offset p q d) f + layout n s (select d f) := by
    unfold layout
    rw [series_mul,← series_add,← series_add]
    apply series_congr
    intro i _
    rw [offset_double]
    unfold select s
    by_cases one : i/d%2 = 1
    · simp only [one,ite_true,mul_one,pow_add]
      ring
    · simp [show i/d%2 = 0 by omega]
  change layout n s f - layout n s (select d f) +
    layout n s (select d f)*2^((q-p)*d) = _
  omega

theorem wide_eq {n p q : ℕ} {f : ℕ → ℕ} (w : p ≤ q) (len : n ≤ 64) (lt : ∀ i < n, f i < 2^p) :
    wide n p q (place n p f) = place n q f := by
  have first : place n p f = layout n (offset p q (32*2)) f := by
    apply series_congr
    intro i hi
    simp [offset,Nat.div_eq_of_lt (show i < 32*2 by omega)]
  have last : offset p q 1 = fun i ↦ p*i+(q-p)*i := by funext i; simp [offset]
  rw [first,wide]
  simp only [move_eq q 32 lt,move_eq q 16 lt,move_eq q 8 lt,move_eq q 4 lt,move_eq q 2 lt,
    move_eq q 1 lt,last]
  apply series_congr
  intro i _
  simp only [← add_mul,Nat.add_sub_of_le w]

end K47N.Spread
end
