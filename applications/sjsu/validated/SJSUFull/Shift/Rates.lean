/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Shift.Count
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
Scalar bounds for the sparse comparison. Values of Q are one in the
planar problem and two in the spatial problem. The latter is also a
common upper bound for computing the error on the central trajectory.
-/

public section
noncomputable section
namespace SJSUShift.Sparse
open SJSUAnalysis SJSUReplay

@[expose] def E : ℝ := 2/10^32
@[expose] def D : ℝ := 4/10^16
@[expose] def L : ℝ := 12000000

variable {b c r R q Q a p : ℝ} {i : ℕ}

theorem monotone (hb : b ∈ Set.Icc (0:ℝ) wide) (hc : c ∈ Set.Icc (0:ℝ) (factor L))
    (hq : q ∈ Set.Icc (0:ℝ) Q) (hr : r ∈ Set.Icc (0:ℝ) R) (i : ℕ) :
    delta b c E D q (state i) (matrix i) r ≤
      delta wide (factor L) E D Q (state i) (matrix i) R := by
  have hb' := hb.1
  have hr' := hr.1
  have hi := hr.2
  have e : 0 ≤ E := by norm_num [E]
  have z : 0 ≤ D := by norm_num [D]
  have bound : ell b E r ≤ ell wide E R := by
    unfold ell
    linarith only [mul_le_mul hb.2 hr.2 hr' (by norm_num [wide])]
  have hh := pow_le_pow_left₀ (show 0 ≤ ell b E r by unfold ell; positivity) bound 2
  have ff : forcing b E D q r ≤ forcing wide E D Q R :=
    add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hi z))
      (mul_le_mul hq.2 hh (sq_nonneg _) (hq.1.trans hq.2))
  have g : 0 ≤ forcing b E D q r :=
    add_nonneg (add_nonneg e (mul_nonneg z hr')) (mul_nonneg hq.1 (sq_nonneg _))
  have u := jumps.center i
  have v := jumps.frame i
  unfold delta
  refine mul_le_mul hc.2 ?_ (by positivity) (hc.1.trans hc.2)
  linarith only [ff,mul_le_mul_of_nonneg_left hi v]

structure Rates (Q R a p : ℝ) : Prop where
  regular : delta wide (factor L) E D Q (2*(1/2^160)) (36/2^96) R ≤ a
  extra : factor L * (1/2^100 + 1/2^35 * R) ≤ p

theorem Rates.cost (h : Rates Q R a p) (i : ℕ) :
    delta wide (factor L) E D Q (state i) (matrix i) R ≤ a + fee i p := by
  have e := h.extra
  have g := h.regular
  unfold state matrix allowanceX fee
  unfold delta at g ⊢
  split <;> linarith only [e,g]

theorem central_rate : Rates 2 (1/10^18) (7/10^26) (4/10^22) := by
  constructor <;> norm_num [delta,forcing,ell,E,D,wide,L,factor]

theorem planar_rate : Rates 1 (4/10^15) (35/10^22) (15/10^19) := by
  constructor <;> norm_num [delta,forcing,ell,E,D,wide,L,factor]

theorem spatial_rate : Rates 2 (2/10^15) (175/10^23) (75/10^20) := by
  constructor <;> norm_num [delta,forcing,ell,E,D,wide,L,factor]

end SJSUShift.Sparse
end
