/-
Copyright (c) 2026. All rights reserved.
-/
module
public import SS9L.FrameProof
public import SS9L.Read
public import SS9.JoinTransport
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The frames on a line through two data points

The public input gives two matrices of signed dyadic entries. Four
auxiliary matrices describe a cubic approximate left inverse. The
calculation makes no assumption that either point is a true derivative.
-/
@[expose] public section
namespace SS9L.Sensitivity
open SS9 SS9.Coeff SS9.Join SS9.Wide SS9.Bands SS9L.Shared
set_option exponentiation.threshold 8192

structure Pair where
  full : Rows
  sample : Rows

structure Witness where
  p : Rows
  q : Rows
  r : Rows
  s : Rows

abbrev DigitsRow := Nat → Int

@[noinline] def decode (s : String) (m : Nat) : Array Int :=
  (Read.wordsAt (Read.start s.toUTF8) (54*m)).1

def part (v : Array Int) (k : Nat) : Rows := fun i ↦ (v[54*k+i]?.getD 0).toNat

def entry (s : String) : Pair :=
  let v := decode s 2
  ⟨part v 0,part v 1⟩

def witness (s : String) : Witness :=
  let v := decode s 4
  ⟨part v 0,part v 1,part v 2,part v 3⟩

def wide (v : Rows) : DigitsRow := fun j ↦ Frames.row (v j)

def drift (f g : DigitsRow) : DigitsRow := fun j ↦ 1000*(f j-g j)

def times (a : Rows) (v : DigitsRow) (i : Nat) :=
  sumTo (fun j ↦ elem a i j * v j) 54

def testRow (v d : DigitsRow) (w : Witness) (i : Nat) : Bool :=
  let U := (unit:Int)
  let D := U^2
  let bound := fun x ↦ 1000*Frames.norm x ≤ D
  decide (5*Frames.norm (v i) ≤ 4*U) &&
  decide (1000*Frames.norm (d i) ≤ U) &&
  decide (Frames.norm (Frames.row (w.p i)) ≤ 470000000*U) &&
  decide (Frames.norm (Frames.row (w.q i)) ≤ 2000000*U) &&
  decide (Frames.norm (Frames.row (w.r i)) ≤ 75000000*U) &&
  decide (Frames.norm (Frames.row (w.s i)) ≤ 1000000*U) &&
  decide (bound (D*2^(320*i) - times w.p v i)) &&
  decide (bound (times w.p d i + times w.q v i)) &&
  decide (bound (times w.q d i + times w.r v i)) &&
  decide (bound (times w.r d i + times w.s v i)) &&
  decide (25*Frames.norm (times w.s d i) ≤ 2*D)

def test (a : Pair) (w : Witness) : Bool :=
  let v := (store 54 (wide a.sample)).read
  let d := (store 54 (drift (wide a.full) v)).read
  every (testRow v d w) 54

def all : List String → List String → Bool
  | [], [] => true
  | a::l, w::r => test (entry a) (witness w) && all l r
  | _, _ => false

/-- The measured directions are encoded in units of one thousand differences. -/
def D (a : Pair) (i j : Nat) := (1000:ℤ)*(elem a.full i j - elem a.sample i j)
def cross (a : Pair) (p : Rows) (i j : Nat) :=
  (1000:ℤ)*(product p a.full i j - product p a.sample i j)
def mixed (a : Pair) (p q : Rows) (i j : Nat) :=
  cross a p i j + product q a.sample i j
def zeroTerm (a : Pair) (p : Rows) (i j : Nat) :=
  Frames.delta i j - product p a.sample i j

abbrev pack (f : DigitsRow) := encode (2^319) 54 f

variable (a : Pair) (p q : Rows) (i j : ℕ)

theorem drift_eq : drift (wide a.full) (wide a.sample) i = pack (D a i) := by
  simp only [drift,wide,Frames.row_eq,pack,D,encode,sub_mul,Finset.sum_sub_distrib,
    Finset.mul_sum,mul_assoc,mul_sub]

theorem times_eq (g : Rows) : times p (wide g) i = pack (product p g i) :=
  Frames.product_eq ⟨fun _ ↦ 0,g,p⟩ i

theorem cross_eq : times p (drift (wide a.full) (wide a.sample)) i = pack (cross a p i) := by
  have E : times p (drift (wide a.full) (wide a.sample)) i =
      1000*(times p (wide a.full) i - times p (wide a.sample) i) := by
    simp only [times,drift,sumTo_range,← Finset.sum_sub_distrib,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [E,times_eq,times_eq]
  simp only [pack,cross,encode,sub_mul,Finset.sum_sub_distrib,Finset.mul_sum,mul_assoc,mul_sub]

theorem mixed_eq : times p (drift (wide a.full) (wide a.sample)) i + times q (wide a.sample) i =
    pack (mixed a p q i) := by
  rw [cross_eq,times_eq]
  simp only [pack,mixed,encode,add_mul,Finset.sum_add_distrib]

theorem zero_eq (hi : i < 54) :
    (unit:ℤ)^2 * 2^(320*i) - times p (wide a.sample) i = pack (zeroTerm a p i) := by
  rw [times_eq]
  have E : (unit:ℤ)^2 * 2^(320*i) = pack (Frames.delta i) := (Frames.diag_eq hi).symm
  rw [E]
  simp only [pack,zeroTerm,encode,sub_mul,Finset.sum_sub_distrib]

theorem product_small (P Q : Rows) :
    (product P Q i j).natAbs ≤ 54*(bias*bias) := by
  rw [product,sumTo_range]
  refine le_trans (Int.natAbs_sum_le _ _) ?_
  have h := Finset.sum_le_card_nsmul (Finset.range 54)
    (fun k ↦ (elem P i k * elem Q k j).natAbs) (bias*bias)
    (fun k _ ↦ by
      rw [Int.natAbs_mul]
      exact Nat.mul_le_mul (Frames.elem_le _ _ _) (Frames.elem_le _ _ _))
  simpa only [Finset.card_range,smul_eq_mul] using h

theorem drift_small : (D a i j).natAbs < 2^319 := by
  rw [D,Int.natAbs_mul]
  have h := (Int.natAbs_sub_le _ _).trans
    (Nat.add_le_add (Frames.elem_le a.full i j) (Frames.elem_le a.sample i j))
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ h) (by decide)

theorem cross_small : (cross a p i j).natAbs ≤ 1000*(54*(bias*bias) + 54*(bias*bias)) := by
  rw [cross,Int.natAbs_mul]
  exact Nat.mul_le_mul_left _ ((Int.natAbs_sub_le _ _).trans
    (Nat.add_le_add (product_small i j p a.full) (product_small i j p a.sample)))

theorem mixed_small : (mixed a p q i j).natAbs < 2^319 :=
  lt_of_le_of_lt (Int.natAbs_add_le _ _) (lt_of_le_of_lt
    (Nat.add_le_add (cross_small a p i j) (product_small i j q a.sample)) (by decide))

theorem zero_small : (zeroTerm a p i j).natAbs < 2^319 :=
  Frames.small ⟨fun _ ↦ 0,a.sample,p⟩ i j

noncomputable section

def dot (u : DigitsRow) (x : State 3) : ℝ :=
  ∑ j : Label 3, pick x j * (u (address j):ℝ)

theorem dot_product (A B : Rows) (i : Label 3) (x : State 3) :
    dot (product A B (address i)) x = (unit:ℝ)^2 * pick (act A (act B x)) i := by
  unfold act
  rw [← read_product,read_row,Finset.mul_sum]
  unfold dot
  apply Finset.sum_congr rfl
  intro j _
  rw [product_formula]
  push_cast
  have pos : (0:ℝ) < unit := by exact_mod_cast unit_pos
  field_simp

theorem dot_elem (A : Rows) (i : Label 3) (x : State 3) :
    dot (elem A (address i)) x = (unit:ℝ) * pick (act A x) i := by
  unfold act
  rw [read_row,Finset.mul_sum]
  unfold dot
  apply Finset.sum_congr rfl
  intro j _
  unfold Join.square
  push_cast
  have pos : (0:ℝ) < unit := by exact_mod_cast unit_pos
  field_simp

theorem dot_add (u v : DigitsRow) (x : State 3) :
    dot (fun j ↦ u j + v j) x = dot u x + dot v x := by
  simp only [dot,Int.cast_add,mul_add,Finset.sum_add_distrib]

theorem dot_sub (u v : DigitsRow) (x : State 3) :
    dot (fun j ↦ u j - v j) x = dot u x - dot v x := by
  simp only [dot,Int.cast_sub,mul_sub,Finset.sum_sub_distrib]

theorem dot_scale (u : DigitsRow) (x : State 3) :
    dot (fun j ↦ 1000*u j) x = 1000 * dot u x := by
  simp only [dot,Int.cast_mul,Int.cast_ofNat,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem dot_eye (i : Label 3) (x : State 3) :
    dot (Frames.delta (address i)) x = (unit:ℝ)^2 * pick x i := by
  have eq (j : Label 3) : Frames.delta (address i) (address j) =
      if i = j then (unit:ℤ)^2 else 0 := by
    simp only [Frames.delta,Fin.val_inj,EmbeddingLike.apply_eq_iff_eq]
    rfl
  simp only [dot,eq,apply_ite Int.cast,Int.cast_zero,mul_ite,mul_zero,
    Finset.sum_ite_eq,Finset.mem_univ,ite_true,Int.cast_pow,Int.cast_natCast]
  rw [mul_comm]

def direction (x : State 3) := (1000:ℝ) • (act a.full x - act a.sample x)

theorem dot_D (i : Label 3) (x : State 3) :
    dot (D a (address i)) x = unit * pick (direction a x) i := by
  unfold D direction
  rw [dot_scale,dot_sub,dot_elem,dot_elem,pick_smul,pick_sub]
  ring

theorem dot_cross (i : Label 3) (x : State 3) :
    dot (cross a p (address i)) x = (unit:ℝ)^2 * pick (act p (direction a x)) i := by
  unfold cross direction
  rw [dot_scale,dot_sub,dot_product,dot_product,map_smul,map_sub,pick_smul,pick_sub]
  ring

theorem dot_mixed (i : Label 3) (x : State 3) :
    dot (mixed a p q (address i)) x = (unit:ℝ)^2 *
      pick (act p (direction a x) + act q (act a.sample x)) i := by
  unfold mixed
  rw [dot_add,dot_cross,dot_product,pick_add,mul_add]

theorem dot_zero (i : Label 3) (x : State 3) :
    dot (zeroTerm a p (address i)) x =
      (unit:ℝ)^2 * pick (x - act p (act a.sample x)) i := by
  unfold zeroTerm
  rw [dot_sub,dot_eye,dot_product,pick_sub,mul_sub]

theorem abs_dot (u : DigitsRow) (small : ∀ j, (u j).natAbs < 2^319) (x : State 3) :
    |dot u x| ≤ (Frames.norm (pack u):ℝ) * ‖x‖ := by
  rw [pack,Frames.norm_eq u small]
  have h := sumTo_cast (fun j ↦ ((u j).natAbs:ℤ))
  have g : (sumTo (fun j ↦ ((u j).natAbs:ℤ)) 54:ℝ) =
      ∑ i : Label 3, |(u (address i):ℝ)| := by
    have H := congrArg (fun t : ℚ ↦ (t:ℝ)) h
    simp only [Rat.cast_sum,Rat.cast_intCast,Int.natCast_natAbs,Int.cast_abs,Rat.cast_abs] at H ⊢
    exact H
  rw [g,Finset.sum_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro k _
  rw [abs_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left (pick_bound _ _) (abs_nonneg _)

end

theorem by_rows (u : ℕ → DigitsRow) (small : ∀ i j, (u i j).natAbs < 2^319)
    (x y : State 3) (r m n : ℕ) (hn : 0 < n)
    (exactRow : ∀ i : Label 3, dot (u (address i)) x = (unit:ℝ)^r * pick y i)
    (cap : ∀ i < 54, (n:ℤ)*Frames.norm (pack (u i)) ≤ (m:ℤ)*(unit:ℤ)^r) :
    ‖y‖ ≤ (m:ℝ)/n * ‖x‖ := by
  refine phase_bound (by positivity) ?_
  intro i
  have pos : (0:ℝ) < unit := by exact_mod_cast unit_pos
  have pos' : (0:ℝ) < n := by exact_mod_cast hn
  have h := abs_dot (u (address i)) (small _) x
  rw [exactRow,abs_mul,abs_of_pos (pow_pos pos _)] at h
  have H := (Int.cast_le (R := ℝ)).mpr (cap (address i) (address i).isLt)
  push_cast at H
  apply (mul_le_mul_iff_right₀ (mul_pos pos' (pow_pos pos r))).mp
  calc
    _ = (n:ℝ) * ((unit:ℝ)^r * |pick y i|) := by ring
    _ ≤ n * ((Frames.norm (pack (u (address i))):ℝ) * ‖x‖) :=
        mul_le_mul_of_nonneg_left h pos'.le
    _ = n * (Frames.norm (pack (u (address i))):ℝ) * ‖x‖ := by ring
    _ ≤ (m:ℝ) * unit^r * ‖x‖ := mul_le_mul_of_nonneg_right H (norm_nonneg _)
    _ = _ := by field_simp

theorem plain (m n : ℕ) (hn : 0 < n)
    (cap : ∀ i < 54, (n:ℤ)*Frames.norm (wide p i) ≤ (m:ℤ)*unit)
    (x : State 3) : ‖act p x‖ ≤ (m:ℝ)/n * ‖x‖ := by
  refine by_rows (elem p) (fun i j ↦ lt_of_le_of_lt (Frames.elem_le _ _ _) (by decide))
    x _ 1 m n hn ?_ ?_
  · simpa only [pow_one] using fun i ↦ dot_elem p i x
  · intro i hi
    rw [pow_one,pack,← Frames.row_eq]
    exact cap i hi

theorem turn (cap : ∀ i < 54, 1000*Frames.norm (drift (wide a.full) (wide a.sample) i) ≤ unit)
    (x : State 3) : ‖direction a x‖ ≤ 1/1000 * ‖x‖ := by
  rw [← Nat.cast_one (R := ℝ)]
  refine by_rows (D a) (drift_small a) x _ 1 1 1000 (by decide) ?_ ?_
  · simpa only [pow_one] using fun i ↦ dot_D a i x
  · intro i hi
    rw [pow_one,← drift_eq]
    norm_num only [Nat.cast_one,Nat.cast_ofNat,one_mul]
    exact cap i hi

theorem constantResidual (cap : ∀ i < 54,
    1000*Frames.norm ((unit:ℤ)^2 * 2^(320*i) - times p (wide a.sample) i) ≤ (unit:ℤ)^2)
    (x : State 3) : ‖x - act p (act a.sample x)‖ ≤ 1/1000 * ‖x‖ := by
  rw [← Nat.cast_one (R := ℝ)]
  refine by_rows (zeroTerm a p) (zero_small a p) x _ 2 1 1000 (by decide)
    (fun i ↦ dot_zero a p i x) ?_
  intro i hi
  rw [← zero_eq _ _ _ hi]
  norm_num only [Nat.cast_one,Nat.cast_ofNat,one_mul]
  exact cap i hi

theorem inside (cap : ∀ i < 54, 1000*Frames.norm
    (times p (drift (wide a.full) (wide a.sample)) i + times q (wide a.sample) i) ≤ (unit:ℤ)^2)
    (x : State 3) :
    ‖act p (direction a x) + act q (act a.sample x)‖ ≤ 1/1000 * ‖x‖ := by
  rw [← Nat.cast_one (R := ℝ)]
  refine by_rows (mixed a p q) (mixed_small a p q) x _ 2 1 1000 (by decide)
    (fun i ↦ dot_mixed a p q i x) ?_
  intro i hi
  rw [← mixed_eq]
  norm_num only [Nat.cast_one,Nat.cast_ofNat,one_mul]
  exact cap i hi

theorem last (cap : ∀ i < 54, 25*Frames.norm
    (times p (drift (wide a.full) (wide a.sample)) i) ≤ 2*(unit:ℤ)^2)
    (x : State 3) : ‖act p (direction a x)‖ ≤ 2/25 * ‖x‖ := by
  refine by_rows (cross a p) (fun i j ↦ lt_of_le_of_lt (cross_small _ _ _ _) (by decide))
    x _ 2 2 25 (by decide) (fun i ↦ dot_cross a p i x) ?_
  intro i hi
  rw [← cross_eq]
  exact cap i hi

structure Estimates (b : Pair) (w : Witness) : Prop where
  sample : ∀ x, ‖act b.sample x‖ ≤ 4/5 * ‖x‖
  dir : ∀ x, ‖direction b x‖ ≤ 1/1000 * ‖x‖
  P : ∀ x, ‖act w.p x‖ ≤ 470000000 * ‖x‖
  Q : ∀ x, ‖act w.q x‖ ≤ 2000000 * ‖x‖
  R : ∀ x, ‖act w.r x‖ ≤ 75000000 * ‖x‖
  S : ∀ x, ‖act w.s x‖ ≤ 1000000 * ‖x‖
  e₀ : ∀ x, ‖x - act w.p (act b.sample x)‖ ≤ 1/1000 * ‖x‖
  e₁ : ∀ x, ‖act w.p (direction b x) + act w.q (act b.sample x)‖ ≤ 1/1000 * ‖x‖
  e₂ : ∀ x, ‖act w.q (direction b x) + act w.r (act b.sample x)‖ ≤ 1/1000 * ‖x‖
  e₃ : ∀ x, ‖act w.r (direction b x) + act w.s (act b.sample x)‖ ≤ 1/1000 * ‖x‖
  e₄ : ∀ x, ‖act w.s (direction b x)‖ ≤ 2/25 * ‖x‖

theorem plain' (m : ℕ) (cap : ∀ i < 54, Frames.norm (Frames.row (p i)) ≤ (m:ℤ)*unit)
    (x : State 3) : ‖act p x‖ ≤ (m:ℝ) * ‖x‖ := by
  have H := plain p m 1 (by decide)
  simp only [Nat.cast_one,div_one,one_mul,wide] at H
  exact H cap x

theorem estimates {w : Witness} (ok : test a w = true) : Estimates a w := by
  simp only [test,table_eq] at ok
  have h (i : ℕ) (hi : i < 54) := every_at ok i hi
  simp only [testRow,Bool.and_eq_true,decide_eq_true_eq,and_assoc] at h
  refine ⟨plain a.sample 4 5 (by decide) (fun i hi ↦ (h i hi).1),
    turn a (fun i hi ↦ (h i hi).2.1),
    plain' w.p 470000000 (fun i hi ↦ (h i hi).2.2.1),
    plain' w.q 2000000 (fun i hi ↦ (h i hi).2.2.2.1),
    plain' w.r 75000000 (fun i hi ↦ (h i hi).2.2.2.2.1),
    plain' w.s 1000000 (fun i hi ↦ (h i hi).2.2.2.2.2.1),
    constantResidual a w.p (fun i hi ↦ (h i hi).2.2.2.2.2.2.1),
    inside a w.p w.q (fun i hi ↦ (h i hi).2.2.2.2.2.2.2.1),
    inside a w.q w.r (fun i hi ↦ (h i hi).2.2.2.2.2.2.2.2.1),
    inside a w.r w.s (fun i hi ↦ (h i hi).2.2.2.2.2.2.2.2.2.1),
    last a w.s (fun i hi ↦ (h i hi).2.2.2.2.2.2.2.2.2.2)⟩

noncomputable def line (t : ℝ) (x : State 3) :=
  act a.sample x + t • (act a.full x - act a.sample x)

def Stable (v : Pair) : Prop := ∀ t : ℝ, |t| ≤ 1000 → ∀ x,
  ‖line v t x‖ ≤ ‖x‖ ∧ ‖x‖ ≤ 600000000 * ‖line v t x‖

theorem sum_limit (v w : State 3) : ‖v‖ ≤ ‖v+w‖ + ‖w‖ := by
  simpa only [add_sub_cancel_right] using norm_sub_le (v+w) w

theorem stable {w : Witness} (h : Estimates a w) : Stable a := by
  intro t ht x
  let y := line a t x
  have small : |t/1000| ≤ 1 := by
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<1000)]
    exact (div_le_one (by norm_num)).mpr ht
  have bound (z : State 3) : ‖(t/1000) • z‖ ≤ ‖z‖ := by
    rw [norm_smul,Real.norm_eq_abs]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right small (norm_nonneg z)
  have eq : y = act a.sample x + (t/1000) • direction a x := by
    dsimp only [y,line,direction]
    rw [smul_smul,div_mul_cancel₀ _ (by norm_num : (1000:ℝ) ≠ 0)]
  constructor
  · change ‖y‖ ≤ _
    rw [eq]
    refine (norm_add_le _ _).trans ?_
    linarith only [h.sample x,h.dir x,bound (direction a x),norm_nonneg x]
  · have term (U : Rows) : ‖act U (act a.sample x)‖ ≤ ‖act U y‖ + ‖act U (direction a x)‖ := by
      have e : act U (act a.sample x) = act U y - (t/1000) • act U (direction a x) := by
        rw [eq,map_add,map_smul,add_sub_cancel_right]
      rw [e]
      exact (norm_sub_le _ _).trans (add_le_add_right (bound _) _)
    have start : ‖x‖ ≤ ‖x - act w.p (act a.sample x)‖ + ‖act w.p (act a.sample x)‖ := by
      simpa only [sub_add_cancel] using norm_add_le (x - act w.p (act a.sample x))
        (act w.p (act a.sample x))
    change ‖x‖ ≤ 600000000 * ‖y‖
    linarith only [start,h.e₀ x,h.e₁ x,h.e₂ x,h.e₃ x,h.e₄ x,h.P y,h.Q y,h.R y,h.S y,
      term w.p,term w.q,term w.r,term w.s,norm_nonneg y,
      sum_limit (act w.p (direction a x)) (act w.q (act a.sample x)),
      sum_limit (act w.q (direction a x)) (act w.r (act a.sample x)),
      sum_limit (act w.r (direction a x)) (act w.s (act a.sample x))]

theorem correct {xs ys : List String} (pass : all xs ys = true) :
    ∀ x ∈ xs, Stable (entry x) := by
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
    cases ys with
    | nil => simp [all] at pass
    | cons b ys =>
      obtain ⟨e,tail⟩ := Bool.and_eq_true_iff.mp pass
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact stable _ (estimates _ e)
      · exact ih tail v hv

structure ListTest (xs : List String) (n : ℕ) : Prop where
  length : xs.length = n
  tested : ∀ x ∈ xs, Stable (entry x)

theorem ListTest.join {xs ys : List String} {m n : ℕ}
    (l : ListTest xs m) (r : ListTest ys n) : ListTest (xs++ys) (m+n) := by
  refine ⟨by rw [List.length_append,l.length,r.length],?_⟩
  intro x hx
  exact Or.elim (List.mem_append.mp hx) (l.tested x) (r.tested x)

end SS9L.Sensitivity
end
