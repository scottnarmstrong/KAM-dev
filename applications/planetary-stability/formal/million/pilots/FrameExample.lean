/-
Copyright (c) 2026. All rights reserved.
-/
module
public import Sensitivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# A counterexample to extrapolating the inverse estimate

The matrix is G + 1000 (A - G). An integer vector has one large coordinate,
but all 54 coordinates of its image are small. This concerns the stress
test on that line alone. Neither matrix is claimed to be a flow derivative.
-/

@[expose] public section
namespace SS9L.Obstruction
open SS9 SS9.Coeff SS9.Join SS9.Bands SS9L.Shared SS9L.Sensitivity

def image (a : Pair) (r : Nat → Int) (i : Nat) : Int :=
  sumTo (fun j ↦ r j * (elem a.sample i j + D a i j)) 54

def check (a : Pair) (v : Array Int) : Bool :=
  let r := fun j : Nat ↦ (v[j]?).getD 0
  decide (600000000 * 1000000001 < |r 4|) &&
    every (fun i ↦ decide (|image a r i| ≤ (unit : ℤ) * 1000000001)) 54

noncomputable def vector (r : Nat → Int) := readPoint (d := 3) fun i ↦ r (address i)

theorem read_vector (r : Nat → Int) (i : Label 3) :
    pick (vector r) i = (r (address i) : ℝ) := by
  simp only [vector,read_pick,Rat.cast_intCast]

theorem coordinates (a : Pair) (r : Nat → Int) (i : Label 3) :
    (image a r (address i) : ℝ) =
    (unit : ℝ) * pick (line a 1000 (vector r)) i := by
  have H := congrArg (fun z : ℚ ↦ (z : ℝ))
    (sumTo_cast (fun j ↦ r j * (elem a.sample (address i) j + D a (address i) j)))
  simp only [Rat.cast_sum,Rat.cast_intCast] at H
  simp only [Int.cast_mul,Int.cast_add] at H
  have E : (image a r (address i) : ℝ) =
      dot (fun j ↦ elem a.sample (address i) j + D a (address i) j) (vector r) := by
    simp only [image,dot,read_vector,Int.cast_add]
    exact H
  rw [E,dot_add,dot_elem,dot_D,line,← direction,pick_add,mul_add]

theorem failure {a : Pair} {v : Array Int} (ok : check a v = true) : ¬ Stable a := by
  let r := fun j : Nat ↦ (v[j]?).getD 0
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
  have bound : ‖line a 1000 (vector r)‖ ≤ 1000000001 := by
    refine phase_bound (by norm_num) ?_
    intro i
    have H : |image a r (address i)| ≤ (unit : ℤ) * 1000000001 :=
      of_decide_eq_true (every_at ok.2 (address i) (address i).isLt)
    have h := (Int.cast_le (R := ℝ)).mpr H
    have pos : (0 : ℝ) < unit := by exact_mod_cast unit_pos
    rw [Int.cast_abs,coordinates,abs_mul,abs_of_pos pos,Int.cast_mul,Int.cast_natCast,
      Int.cast_ofNat] at h
    exact (mul_le_mul_iff_right₀ pos).mp h
  have large : 600000000 * 1000000001 < |r 4| := ok.1
  have h : (600000000 : ℝ) * 1000000001 < |(r 4 : ℝ)| := by exact_mod_cast large
  have coord := pick_bound (vector r) (address.symm 4)
  rw [read_vector,Equiv.apply_symm_apply] at coord
  intro valid
  have e := (valid 1000 (by norm_num) (vector r)).2
  exact (not_lt_of_ge (coord.trans (e.trans
    (mul_le_mul_of_nonneg_left bound (by norm_num))))) h

end SS9L.Obstruction
end
