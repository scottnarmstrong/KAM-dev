/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Analysis.Doubling
public import SJSUFull.Analysis.Table
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! Compact trigonometric tests and the conversion to Kepler's equation. -/
public section
noncomputable section
namespace SJSUAnalysis.Trig
open Real

@[expose] def advance (p : Pair) : ℕ → Pair
  | 0 => p
  | n+1 => next (advance p n)

theorem shift (m : ℤ) (i n : ℕ) :
    run m (i+n) = advance (run m i) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [← Nat.add_assoc,run,advance,ih]

theorem more {m : ℤ} {i : ℕ} {p q : Pair}
    (h : run m i = p) (e : advance p 16 = q) : run m (i+16) = q := by
  rw [shift,h,e]

@[expose] def Good (x y s c : ℝ) :=
  |sin x-s| ≤ y ∧ |cos x-c| ≤ y

@[expose] def box (m s c : ℤ) :=
  Good (angle m) (2/10^76) ((s:ℝ)/10^76) ((c:ℝ)/10^76)

theorem short {m : ℤ} {p : Pair} {s c : ℤ}
    (h : run m 160 = p) (hm : |angle m| ≤ 8)
    (hs : |value p.s-(s:ℝ)/10^76| ≤ 1/10^76)
    (hc : |value p.c-(c:ℝ)/10^76| ≤ 1/10^76) : box m s c := by
  have hh := accurate hm
  rw [h] at hh
  exact ⟨(chain hh.1 hs).trans (by norm_num),(chain hh.2 hc).trans (by norm_num)⟩

theorem pi_close {m c : ℤ} (h : box m 0 c)
    (hl : 3 ≤ angle m) (hu : angle m ≤ 4) :
    |π-angle m| ≤ 4/10^76 := by
  have h₁ : |angle m-π| ≤ π/2 := by rw [abs_le]; constructor <;> linarith [pi_gt_three,pi_lt_four]
  have h₂ := mul_abs_le_abs_sin h₁
  rw [sin_sub_pi, abs_neg] at h₂
  have h₃ := h.1
  rw [Int.cast_zero,zero_div,sub_zero] at h₃
  have h₄ : (1:ℝ)/2 ≤ 2/π := by rw [le_div_iff₀ pi_pos]; linarith [pi_lt_four]
  rw [abs_sub_comm]
  linarith [mul_le_mul_of_nonneg_right h₄ (abs_nonneg (angle m-π))]

theorem kepler_close (i : Fin 3) {m s c : ℤ} (h : box m s c)
    (hr : |angle m-PlanarModel.ecc i*((s:ℝ)/10^76)-PlanarModel.mean i| ≤ 2/10^76) :
    Good (PlanarModel.anomaly i) (5/10^76) ((s:ℝ)/10^76) ((c:ℝ)/10^76) := by
  have he := PlanarModel.ecc_mem i
  have hh := PlanarModel.kepler_distance (x := angle m) he (PlanarModel.kepler i)
  have he' : |PlanarModel.ecc i * (sin (angle m)-(s:ℝ)/10^76)| ≤ 1/10*(2/10^76) := by
    rw [abs_mul,abs_of_nonneg he.1]
    exact mul_le_mul he.2 h.1 (abs_nonneg _) (by norm_num)
  have hres : |angle m-PlanarModel.ecc i*sin (angle m)-PlanarModel.mean i| ≤
      2/10^76 + 1/10*(2/10^76) := by
    convert (abs_sub _ _).trans (add_le_add hr he') using 2
    ring
  have hx : |PlanarModel.anomaly i-angle m| ≤ 3/10^76 := by rw [abs_sub_comm]; linarith
  exact ⟨(chain ((abs_sin_sub_sin_le _ _).trans hx) h.1).trans (by norm_num),
         (chain ((abs_cos_sub_cos_le _ _).trans hx) h.2).trans (by norm_num)⟩

end SJSUAnalysis.Trig
end
