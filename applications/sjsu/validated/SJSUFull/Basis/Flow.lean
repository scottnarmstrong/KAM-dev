/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Basis.Radius
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Scalar properties of the norms of transfers of the true variational flow.
They are independent of any proposed frame. Only times in the finite
interval are needed. Time indexing starts at zero in either direction.
-/

public section
noncomputable section
namespace SJSUBasis.Radius

structure Flow where
  gain : ℕ → ℕ → ℝ
  pos : ∀ i j, 0 ≤ gain i j
  refl : ∀ i ≤ 4000000, gain i i ≤ 1
  split : ∀ i j k, gain i k ≤ gain i j * gain j k
  forward : ∀ i < 4000000, gain (i+1) i ≤ 5/3
  backward : ∀ i < 4000000, gain i (i+1) ≤ 5/3

namespace Flow

@[expose] def factor (i j : ℕ) := (3/5:ℝ)^((i-j)+(j-i))

theorem factor_pos (i j : ℕ) : 0 < factor i j := by unfold factor; positivity

variable (f : Flow)

theorem advance {i n : ℕ} (h : i+n ≤ 4000000) :
    f.gain (i+n) i * (3/5)^n ≤ 1 ∧ f.gain i (i+n) * (3/5)^n ≤ 1 := by
  induction n with
  | zero => simp [f.refl i (by omega)]
  | succ n ih =>
    obtain ⟨hl,hr⟩ := ih (by omega)
    rw [pow_succ]
    have hp : (0:ℝ) ≤ (3/5)^n*(3/5) := by positivity
    constructor
    · have h1 := (f.split (i+n+1) (i+n) i).trans
        (mul_le_mul_of_nonneg_right (f.forward (i+n) h) (f.pos _ _))
      exact (mul_le_mul_of_nonneg_right h1 hp).trans (by linarith)
    · have h1 := (f.split i (i+n) (i+n+1)).trans
        (mul_le_mul_of_nonneg_left (f.backward (i+n) h) (f.pos _ _))
      exact (mul_le_mul_of_nonneg_right h1 hp).trans (by linarith)

theorem shifts {i j : ℕ} (hi : i ≤ 4000000) (hj : j ≤ 4000000) :
    f.gain i j * factor i j ≤ 1 := by
  unfold factor
  rcases le_total j i with h|h
  · have a := (f.advance (i := j) (n := i-j) (by omega)).1
    rw [Nat.add_sub_of_le h] at a
    simpa [Nat.sub_eq_zero_of_le h] using a
  have a := (f.advance (i := i) (n := j-i) (by omega)).2
  rw [Nat.add_sub_of_le h] at a
  simpa [Nat.sub_eq_zero_of_le h] using a

theorem shiftOutput {i j : ℕ} (hi : i ≤ 4000000) (hj : j ≤ 4000000) (k : ℕ) :
    f.gain i k * factor i j ≤ f.gain j k := by
  calc
    _ ≤ f.gain i j * f.gain j k * factor i j :=
      mul_le_mul_of_nonneg_right (f.split _ _ _) (factor_pos _ _).le
    _ = f.gain i j * factor i j * f.gain j k := by ring
    _ ≤ _ := mul_le_of_le_one_left (f.pos _ _) (f.shifts hi hj)

theorem shifted {i j p q : ℕ} (hi : i ≤ 4000000) (hj : j ≤ 4000000)
    (hp : p ≤ 4000000) (hq : q ≤ 4000000) :
    f.gain i p * (factor i j * factor q p) ≤ f.gain j q := by
  rw [← mul_assoc]
  calc
    _ ≤ f.gain j p * factor q p :=
      mul_le_mul_of_nonneg_right (f.shiftOutput hi hj p) (factor_pos _ _).le
    _ ≤ (f.gain j q * f.gain q p) * factor q p :=
      mul_le_mul_of_nonneg_right (f.split _ _ _) (factor_pos _ _).le
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_of_le_one_right (f.pos _ _) (f.shifts hq hp)

end Flow
end SJSUBasis.Radius
end
