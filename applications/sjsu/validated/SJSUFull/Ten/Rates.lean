/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SJSUFull.Ten.Charges
public import SJSUFull.Shift.Count
public import SJSUFull.Shift.Enclosed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
For the ten-million-year block test we allow a jump only once per
10,000 steps. The first comparison follows the central trajectory.
The second compares new trajectories on a shorter interval.
-/
public section
noncomputable section
namespace SJSUReplay.Ten.Windows
open SJSUAnalysis SJSUShift
open SJSUShift.Sparse (sum index number next few)

@[expose] def L : ℝ := 111000000
@[expose] def E : ℝ := 2/10^36
@[expose] def D : ℝ := 2/10^18

theorem jumps : Jumps L U V := by
  constructor <;> intro i <;> by_cases h : (i+1)%10000 = 0 <;> norm_num [L,U,V,fee,h]

structure Estimate (n : ℕ) (R u a p : ℝ) : Prop where
  start : 0 ≤ u
  step : 0 ≤ a
  restart : 0 ≤ p
  regular : delta wide (SJSUShift.factor L) E D 1 (2*(1/2^160)) (24/2^96) R ≤ a
  extra : SJSUShift.factor L * (1/2^110 + 12/2^56 * R) ≤ p
  total : u + n*a + (↑(n/10000+1 : ℕ) : ℝ)*p ≤ R
  small : wide*R ≤ 9/10^13

variable {m n i k : ℕ} {u a p R r b c : ℝ}

theorem Estimate.bound (h : Estimate n R u a p) (rev : Bool) (k : ℕ) (hi : i ≤ n) :
    sum rev k u a p i ∈ Set.Icc (0:ℝ) R := by
  have hh : number rev k i ≤ n/10000+1 := by have := few rev k i; omega
  have ha := h.step
  have hp := h.restart
  have hu := h.start
  unfold sum
  exact ⟨by positivity,(add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr hi) ha)) (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hh) hp)).trans
    h.total⟩

theorem Estimate.cost (h : Estimate n R u a p) (hb : b ∈ Set.Icc (0:ℝ) wide)
    (hc : c ≤ SJSUShift.factor L) (hr : r ∈ Set.Icc (0:ℝ) R) (i : ℕ) :
    delta b c E D 1 (U i) (V i) r ≤ a + fee i p := by
  have e : 0 ≤ E := by norm_num [E]
  have z : 0 ≤ D := by norm_num [D]
  have t := hr.1
  have t' := hb.1
  have bound : ell b E r ≤ ell wide E R := by
    unfold ell
    linarith only [mul_le_mul hb.2 hr.2 t (by norm_num [wide])]
  have hh := pow_le_pow_left₀ (show 0 ≤ ell b E r by unfold ell; positivity) bound 2
  have ff : forcing b E D 1 r ≤ forcing wide E D 1 R := by
    unfold forcing
    linarith only [hh,mul_le_mul_of_nonneg_left hr.2 z]
  have g : 0 ≤ forcing b E D 1 r := by unfold forcing; positivity
  have hv := jumps.frame i
  have hu := jumps.center i
  have hh' : delta b c E D 1 (U i) (V i) r ≤
      delta wide (SJSUShift.factor L) E D 1 (U i) (V i) R := by
    unfold delta
    refine mul_le_mul hc ?_ (by positivity) (by norm_num [SJSUShift.factor,L])
    linarith only [ff,mul_le_mul_of_nonneg_left hr.2 hv]
  apply hh'.trans
  have main := h.regular
  have extra := h.extra
  unfold U V fee
  unfold delta at main ⊢
  split <;> linarith only [main,extra]

theorem central : Estimate 40000000 (1/10^20) (1/10^21) (7/10^29) (9/10^26) := by
  constructor <;> norm_num [delta,forcing,ell,E,D,wide,L,SJSUShift.factor]

theorem localEstimate :
    Estimate 4000000 (6/10^17) (315/10^19) (7/10^24) (13/10^25) := by
  constructor <;> norm_num [delta,forcing,ell,E,D,wide,L,SJSUShift.factor]

end SJSUReplay.Ten.Windows
end
