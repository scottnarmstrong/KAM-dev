/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Polynomial.SquareRange
public import SJSUFull.Analysis.Tolerances
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Initial radial comparison using the stored approximation to the solar parameter. -/
public section
noncomputable section
namespace SJSUPacked
open Set SJSUAnalysis

theorem small_power {a b : ℕ} (h : b ≤ a) :
    (2:ℝ)^(a-b) / 2^a = 1 / 2^b := by
  apply (div_eq_div_iff (by positivity) (by positivity)).mpr
  rw [← pow_add,Nat.sub_add_cancel h,one_mul]

private theorem ratio (s w m u : ℝ) (hu : 0 < u) :
    (s/u^2)^3 * (w/u)^2 - (m/u)^2 = (s^3*w^2-m^2*u^6)/u^8 := by
  field_simp

theorem stored_radial (s w m : ℤ)
    (test : (s^3*w^2 - m^2*2^960).natAbs ≤ 2^(1280-126)) :
    |((s:ℝ)/2^320)^3 * ((w:ℝ)/2^160)^2 - ((m:ℝ)/2^160)^2| ≤ 1/2^126 := by
  have hh := int_bound test
  rw [Int.cast_sub,Int.cast_mul,Int.cast_mul,Int.cast_pow,Int.cast_pow,Int.cast_pow,
    Int.cast_pow,Int.cast_ofNat,Nat.cast_pow,Nat.cast_ofNat] at hh
  have hu : (0:ℝ) < 2^160 := by positivity
  have eq := ratio s w m _ hu
  rw [← pow_mul,← pow_mul,← pow_mul] at eq
  change |((s:ℝ)/2^(160*2))^3 * ((w:ℝ)/2^160)^2 - ((m:ℝ)/2^160)^2| ≤ 1/2^126
  rw [eq,abs_div,abs_of_pos (by positivity : 0 < (2:ℝ)^(160*8))]
  exact (div_le_div_of_nonneg_right hh (by positivity : (0:ℝ) ≤ 2^1280)).trans_eq
    (small_power (by decide : 126 ≤ 1280))

theorem radial_initial {κ : ℝ} (s w m : ℤ) (hk : κ ∈ Icc (39:ℝ) 40)
    (hm : |κ - (m:ℝ)/2^160| ≤ 1/2^160)
    (test : (s^3*w^2 - m^2*2^960).natAbs ≤ 2^(1280-126)) :
    |((s:ℝ)/2^320)^3 * ((w:ℝ)/2^160)^2 - κ^2| ≤ planarTolerance.initial := by
  have hu : 1/(2:ℝ)^160 ≤ 1 := by norm_num
  have h := abs_le.mp hm
  have hb : |κ + m/2^160| ≤ 81 := by
    rw [abs_le]
    constructor <;> linarith [hk.1,hk.2,h.1,h.2]
  have hs : |((m:ℝ)/2^160)^2 - κ^2| ≤ 81/2^160 := by
    rw [abs_sub_comm,sq_sub_sq,abs_mul]
    apply (mul_le_mul hb hm (abs_nonneg _) (by norm_num)).trans
    norm_num
  apply (abs_sub_le _ (((m:ℝ)/2^160)^2) _).trans
  exact (add_le_add (stored_radial _ _ _ test) hs).trans (by norm_num [planarTolerance])

end SJSUPacked
end
