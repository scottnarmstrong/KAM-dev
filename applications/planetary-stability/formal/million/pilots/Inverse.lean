/-
Copyright (c) 2026. All rights reserved.
-/
module
public import SS9L.FrameProof
public import SS9.JoinTransport
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# When the integer representation can hold a usable inverse

An inverse bounded in the state norm can be rounded entrywise on the
existing grid. The conclusion gives the actual Boolean frame test.
This is an existence result. It does not assert that floating-point
elimination in any particular implementation will find those entries.
-/
@[expose] public section
noncomputable section
namespace SS9L.Inverses
open SS9 SS9.Coeff SS9.Join SS9.Wide SS9.Bands SS9L.Shared
set_option exponentiation.threshold 8192
abbrev X := State 3
abbrev Idx := Label 3

/-- Place low fields first. -/
def write : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | n+1, f => f 0 + 2^128 * write n (fun i ↦ f (i+1))

theorem get {n j : ℕ} {f : ℕ → ℕ} (h : ∀ i, f i < 2^128) (hj : j < n) :
    write n f / 2^(128*j) % 2^128 = f j := by
  induction n generalizing f j with
  | zero => omega
  | succ n ih =>
    cases j with
    | zero =>
      rw [Nat.mul_zero,pow_zero,Nat.div_one,write,Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (h 0)]
    | succ j =>
      rw [Nat.mul_succ, Nat.add_comm (128*j), pow_add, ← Nat.div_div_eq_div_mul, write,
        Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt (h 0), Nat.zero_add]
      exact ih (fun i ↦ h (i+1)) (by omega)

theorem write_lt (n : ℕ) {f : ℕ → ℕ} (h : ∀ i, f i < 2^128) :
    write n f < 2^(128*n) := by
  induction n generalizing f with
  | zero => simp [write]
  | succ n ih =>
    have a := ih (f := fun i ↦ f (i+1)) (fun i ↦ h (i+1))
    have c := h 0
    rw [write, Nat.mul_succ, pow_add, Nat.mul_comm (2^(128*n))]
    omega

def digit (x : ℝ) : ℕ := (⌊x * unit⌋ + (bias:ℤ)).toNat

theorem floor_fits {x : ℝ} (h : |x| ≤ 649995000) :
    -(bias:ℤ) ≤ ⌊x * unit⌋ ∧ ⌊x * unit⌋ < (bias:ℤ) := by
  obtain ⟨l,r⟩ := abs_le.mp h
  rw [Int.le_floor,Int.floor_lt]
  norm_num [unit,bias]
  constructor <;> linarith

theorem digit_lt {x : ℝ} (h : |x| ≤ 649995000) : digit x < 2^128 := by
  obtain ⟨l,r⟩ := floor_fits h
  unfold digit
  norm_num [bias] at l r ⊢
  omega

theorem digit_val {x : ℝ} (h : |x| ≤ 649995000) :
    (digit x:ℤ) - bias = ⌊x * unit⌋ := by
  obtain ⟨l,r⟩ := floor_fits h
  unfold digit
  omega

def unindex (i : ℕ) : Idx := address.symm ⟨i%54, Nat.mod_lt _ (by decide)⟩

theorem relabel (i : Idx) : unindex (address i) = i := by
  unfold unindex
  exact (congrArg address.symm (Fin.ext (Nat.mod_eq_of_lt (address i).isLt))).trans
    (address.symm_apply_apply _)

def rounded (F : Idx → Idx → ℝ) : Rows :=
  fun i ↦ write 54 (fun j ↦ digit (F (unindex i) (unindex j)))

theorem rounded_word {F : Idx → Idx → ℝ} (h : ∀ i j, |F i j| ≤ 649995000) (i : ℕ) :
    rounded F i < 2^(128*54) := write_lt _ fun _ ↦ digit_lt (h _ _)

theorem rounded_value {F : Idx → Idx → ℝ} (h : ∀ i j, |F i j| ≤ 649995000) (i j : Idx) :
    elem (rounded F) (address i) (address j) = ⌊F i j * unit⌋ := by
  unfold elem rounded
  rw [get (fun k ↦ digit_lt (h _ _)) (address j).isLt,relabel,relabel,digit_val (h _ _)]

theorem precision (x : ℝ) : |(⌊x * unit⌋:ℝ) / unit - x| ≤ 1/10^28 := by
  have a := Int.floor_le (x * (unit:ℝ))
  have b := Int.lt_floor_add_one (x * (unit:ℝ))
  rw [abs_le]
  rw [show (unit:ℝ) = 79228162514264337593543950336 by norm_num [unit]] at a b ⊢
  constructor <;> linarith

def basis (j : Idx) : X := readPoint (byColumn (eye 3) j)

theorem basis_small (j : Idx) : ‖basis j‖ ≤ 1 := by
  apply phase_bound (by norm_num)
  intro k
  rw [basis,read_pick,byColumn,eye]
  split <;> norm_num

theorem basis_sum (x : X) : combine basis x = x := by
  apply sub_eq_zero.mp
  apply norm_le_zero_iff.mp
  apply phase_bound le_rfl
  intro i
  have step := read_identity x i
  rw [readMap,columns_apply] at step
  rw [pick_sub,show pick (combine basis x) i = pick x i from step,sub_self,abs_zero]

def entries (T : X →ₗ[ℝ] X) (i j : Idx) := pick (T (basis j)) i

theorem pointwise {T : X →ₗ[ℝ] X} (h : ∀ x, ‖T x‖ ≤ 649994999 * ‖x‖) (i j : Idx) :
    |entries T i j| ≤ 649995000 := by
  apply (pick_bound _ _).trans
  linarith only [h (basis j),basis_small j]

theorem column {T : X →ₗ[ℝ] X} (h : ∀ x, ‖T x‖ ≤ 649994999 * ‖x‖) (j : Idx) :
    ‖readPoint (byColumn (Join.square (rounded (entries T))) j) - T (basis j)‖ ≤ 1/10^28 := by
  apply phase_bound (by norm_num)
  intro i
  rw [pick_sub,read_pick,byColumn,Join.square,rounded_value (pointwise h),Rat.cast_div,
    Rat.cast_intCast,Rat.cast_natCast]
  exact precision (entries T i j)

theorem contribution (z : Idx → X) (x : X) (h : ∀ j, ‖z j‖ ≤ 1/10^28) :
    ‖combine z x‖ ≤ 1/10^25 * ‖x‖ := by
  refine (combined_bound h x).trans ?_
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg x)
  norm_num

theorem approximate {T : X →ₗ[ℝ] X} (h : ∀ x, ‖T x‖ ≤ 649994999 * ‖x‖) (x : X) :
    ‖act (rounded (entries T)) x - T x‖ ≤ (1/10^25) * ‖x‖ := by
  have E : T x = combine (fun j ↦ T (basis j)) x := by
    conv => lhs;rw [← basis_sum x]
    simp only [combine,map_sum,map_smul]
  rw [E,act,readMap,columns_apply,combined_sub]
  apply contribution
  exact column h

/-- A row of signs attains the row sum in the state norm. -/
def signs (F : Square 3) (i : Idx) : Point 3 :=
  fun j ↦ if 0 ≤ F i j then 1 else -1

theorem attained (F : Square 3) (i : Idx) :
    pick (readMap F (readPoint (signs F i))) i = (magnitude F i:ℝ) := by
  rw [read_row,magnitude,Rat.cast_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [read_pick,signs]
  split
  next h => rw [abs_of_nonneg h,Rat.cast_one,one_mul]
  next h => rw [abs_of_neg (lt_of_not_ge h),Rat.cast_neg,Rat.cast_one,Rat.cast_neg,neg_one_mul]

theorem exact_norm {F : Square 3} {b : ℝ} (hb : 0 ≤ b) (h : ∀ x, ‖readMap F x‖ ≤ b*‖x‖)
    (i : Idx) : (magnitude F i:ℝ) ≤ b := by
  let x := readPoint (signs F i)
  have size : ‖x‖ ≤ 1 := by
    apply phase_bound (by norm_num)
    intro k
    unfold x
    rw [read_pick,signs]
    split <;> norm_num
  rw [← attained F i]
  apply (le_abs_self _).trans
  apply (pick_bound _ _).trans
  refine (h (readPoint (signs F i))).trans ?_
  have V := (mul_le_mul_of_nonneg_left size hb).trans_eq (mul_one _)
  unfold x at V
  exact V


/-- Sufficient inequalities for the executable frame test expressed
using the action on real vectors. -/
theorem passes (w : SS9.Wide.Node)
    (b : ∀ x, ‖act w.frame x‖ ≤ (220/100:ℝ) * ‖x‖)
    (p : ∀ x, ‖act w.inverse x‖ ≤ (649995000:ℝ) * ‖x‖)
    (e : ∀ x, ‖x - act w.inverse (act w.frame x)‖ ≤ (6/10^6:ℝ) * ‖x‖) :
    Frames.frame w = true := by
  have E (x : X) :
      ‖readMap (discrepancy (Join.square w.inverse) (Join.square w.frame)) x‖ ≤
        (6/10^6:ℝ) * ‖x‖ := by
    refine phase_bound (by exact mul_nonneg (by norm_num) (norm_nonneg x)) ?_
    intro i
    rw [← Coeff.residual]
    unfold act at e
    exact (pick_bound _ _).trans (e x)
  simp only [Frames.frame,table_eq]
  apply every_of
  intro i hi
  simp only [Frames.size_eq,Frames.error_eq w hi,Bool.and_eq_true,decide_eq_true_eq]
  let k := address.symm ⟨i,hi⟩
  have addr : (address k).val = i := congrArg Fin.val (address.apply_symm_apply _)
  have f₁ : magnitude (Join.square w.frame) k ≤ (220/100:ℚ) := by
    apply (Rat.cast_le (K := ℝ)).mp
    simp only [Rat.cast_div,Rat.cast_ofNat]
    exact exact_norm (by norm_num) b k
  have f₂ : magnitude (Join.square w.inverse) k ≤ 649995000 := by
    apply (Rat.cast_le (K := ℝ)).mp
    simp only [Rat.cast_ofNat]
    exact exact_norm (by norm_num) p k
  have f₃ : magnitude (discrepancy w.corner.P w.corner.F) k ≤ 6/10^6 := by
    apply (Rat.cast_le (K := ℝ)).mp
    simp only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_pow]
    exact exact_norm (by norm_num) E k
  rw [mag_formula,addr,div_le_div_iff₀ unit_pos (by norm_num),mul_comm] at f₁
  rw [mag_formula,addr,div_le_iff₀ unit_pos] at f₂
  rw [SS9.Wide.error_formula,addr,
    div_le_div_iff₀ (pow_pos (show (0:ℚ) < coarse from unit_pos) 2) (by norm_num),mul_comm] at f₃
  refine ⟨⟨?_,?_⟩,?_⟩
  · change 100 * Join.size w.frame i ≤ 220 * (unit:ℤ)
    exact_mod_cast f₁
  · change Join.size w.inverse i ≤ 649995000 * (unit:ℤ)
    exact_mod_cast f₂
  · exact_mod_cast f₃

/-- State the norm criterion without projections from a computed node. -/
theorem passes_rows (state : ℕ → ℤ) (F P : Rows)
    (b : ∀ x, ‖act F x‖ ≤ (220/100:ℝ) * ‖x‖)
    (p : ∀ x, ‖act P x‖ ≤ (649995000:ℝ) * ‖x‖)
    (e : ∀ x, ‖x - act P (act F x)‖ ≤ (6/10^6:ℝ) * ‖x‖) :
    Frames.frame ⟨state,F,P⟩ = true := by
  refine passes ⟨state,F,P⟩ ?_ ?_ ?_ <;> dsimp only
  · exact b
  · exact p
  · exact e

theorem reverse_bound (g : X ≃ₗ[ℝ] X)
    (h : ∀ x, ‖x‖ ≤ (649994999:ℝ) * ‖g x‖) (x : X) :
    ‖g.symm x‖ ≤ 649994999 * ‖x‖ := by
  have a := h (g.symm x)
  rw [g.apply_symm_apply x] at a
  exact a

theorem inverse {F : Rows} (h : ∀ x, ‖x‖ ≤ (649994999:ℝ) * ‖act F x‖) :
    ∃ T : X →ₗ[ℝ] X, (∀ x, T (act F x) = x) ∧ (∀ x, ‖T x‖ ≤ 649994999 * ‖x‖) := by
  have a : Function.Injective (act F) := by
    refine LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr ?_)
    intro x hx
    apply norm_le_zero_iff.mp
    simpa only [hx,norm_zero,mul_zero] using h x
  let g := LinearEquiv.ofBijective (act F) ⟨a,LinearMap.surjective_of_injective a⟩
  refine ⟨g.symm.toLinearMap,fun x ↦ g.symm_apply_apply x,?_⟩
  exact reverse_bound g h

theorem available (F : Rows) (state : ℕ → ℤ)
    (b : ∀ x, ‖act F x‖ ≤ (220/100:ℝ) * ‖x‖)
    (c : ∀ x, ‖x‖ ≤ (649994999:ℝ) * ‖act F x‖) :
    ∃ P : Rows, (∀ i, P i < 2^(128*54)) ∧ Frames.frame ⟨state,F,P⟩ = true := by
  obtain ⟨T,eq,h⟩ := inverse c
  refine ⟨rounded (entries T),rounded_word (pointwise h),
    passes_rows state F (rounded (entries T)) b ?_ ?_⟩
  · intro x
    have a := norm_le_norm_sub_add (act (rounded (entries T)) x) (T x)
    exact a.trans (by linarith only [approximate h x,h x,norm_nonneg x])
  · intro x
    have d := approximate h (act F x)
    rw [eq x,norm_sub_rev] at d
    exact d.trans (by linarith only [b x,norm_nonneg x])

/-- Allow arbitrary additional perturbations, using the operator norm
of the perturbation rather than separate relative bounds on entries. -/
theorem nearby (L : X → X) (F : Rows) (state : ℕ → ℤ)
    (bounds : ∀ x, ‖L x‖ ≤ ‖x‖ ∧ ‖x‖ ≤ (600000000:ℝ) * ‖L x‖)
    (distance : ∀ x, ‖act F x - L x‖ ≤ 1/10^10 * ‖x‖) :
    ∃ P : Rows, (∀ i, P i < 2^(128*54)) ∧ Frames.frame ⟨state,F,P⟩ = true := by
  apply available
  · intro x
    have H := norm_le_norm_sub_add (act F x) (L x)
    linarith only [H,(bounds x).1,distance x,norm_nonneg x]
  · intro x
    have H := norm_le_norm_sub_add (L x) (act F x)
    rw [norm_sub_rev] at H
    linarith only [H,(bounds x).2,distance x,norm_nonneg (act F x)]

end SS9L.Inverses
end
end
