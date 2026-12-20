/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Polynomial.IntegerObs
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Each element reading needs only three integer witnesses per body. -/
public section
noncomputable section
namespace SJSUPacked
open Set SJSUAnalysis SJSUAnalysis.Edge SJSUAnalysis.Orbital SJSUAnalysis.PlanarModel

structure Sample where
  w : ℤ
  a : ℤ
  e : ℤ

/-- All tests use unbounded integers. The temporary quantity w represents
the reciprocal radius, a the reciprocal of the axis, and e the square of
the eccentricity. -/
structure Observed (r : Reading) (z : PointI) (i : Fin 3) (y : Sample) : Prop where
  R : 16*U ≤ squareAt z 0 i ∧ squareAt z 0 i ≤ 1089*U
  V : squareAt z 1 i ≤ 49*U
  w : 0 ≤ y.w ∧ y.w ≤ D
  a : 0 ≤ y.a ∧ y.a ≤ D
  e : 0 ≤ y.e ∧ y.e ≤ D
  recip : tinyI (squareAt z 0 i*y.w^2-U*D^2) (U*D^2)
  energy : tinyI (nominalGM i*(y.a-2*y.w)+squareAt z 1 i*D) (U*D)
  angular : tinyI (nominalGM i*(y.e-D)*U+
    (squareAt z 0 i*squareAt z 1 i-dotAt z i^2)*y.a) (U^2*D)
  axisGrid : OnGrid48 r.inverse y.a
  squareGrid : OnGrid48 r.square y.e

theorem unit_scaled {a : ℤ} (h : 0 ≤ a ∧ a ≤ D) : scaled a ∈ Icc (0:ℝ) 1 := by
  refine ⟨div_nonneg (by exact_mod_cast h.1) D_pos.le,(div_le_iff₀ D_pos).mpr ?_⟩
  rw [one_mul]
  exact_mod_cast h.2

variable {r : Reading} {z : PointI} {i : Fin 3} {y : Sample}

theorem recip_check {q w : ℤ} (h : tinyI (q*w^2-U*D^2) (U*D^2)) :
    |squared q * scaled w ^ 2 - 1| ≤ 1/10^14 := by
  have hh := tiny (by rw [Int.cast_mul,Int.cast_pow]; exact mul_pos U_pos (pow_pos D_pos _)) h
  have hu := U_pos
  have hd := D_pos
  rw [Int.cast_sub,Int.cast_mul,Int.cast_pow,Int.cast_mul,Int.cast_pow] at hh
  have eq : squared q * scaled w ^ 2 - 1 =
      ((q:ℝ)*w^2-U*(D:ℝ)^2) / ((U:ℝ)*D^2) := by
    unfold squared scaled
    field_simp
  rw [eq]
  exact hh.trans (by norm_num)

theorem repair {κ g x b : ℝ} (h : |g*x+b| ≤ 1/10^15)
    (hu : |κ-g| ≤ 1/10^20) (hx : |x| ≤ 2) :
    |κ*x+b| ≤ 1/10^14 := by
  rw [show κ*x+b = g*x+b+(κ-g)*x by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul]
  exact (add_le_add h (mul_le_mul hu hx (abs_nonneg _) (by norm_num))).trans (by norm_num)

theorem energy_check {g a b w : ℤ} (h : tinyI (g*(a-2*w)+b*D) (U*D)) :
    |squared g * (scaled a-2*scaled w) + squared b| ≤ 1/10^15 := by
  have hh := tiny (by rw [Int.cast_mul]; exact mul_pos U_pos D_pos) h
  have hu := U_pos
  have hd := D_pos
  simp only [Int.cast_mul,Int.cast_add,Int.cast_sub,Int.cast_ofNat] at hh
  convert hh using 2
  unfold squared scaled
  field_simp

theorem angular_check {g q v p e a : ℤ}
    (h : tinyI (g*(e-D)*U+(q*v-p^2)*a) (U^2*D)) :
    |squared g * (scaled e-1) + (squared q*squared v-(squared p)^2)*scaled a| ≤ 1/10^15 := by
  have hh := tiny (by rw [Int.cast_mul,Int.cast_pow]; exact mul_pos (pow_pos U_pos _) D_pos) h
  have hu := U_pos
  have hd := D_pos
  simp only [Int.cast_mul,Int.cast_add,Int.cast_sub,Int.cast_pow] at hh
  convert hh using 2
  unfold squared scaled
  field_simp

theorem Observed.real (h : Observed r z i y) :
    Observation (gm (l^2) c i) ((readPoint z 160).1 i) ((readPoint z 160).2 i)
      (scaled y.a) (scaled y.e) := by
  have ha := unit_scaled h.a
  have hw := unit_scaled h.w
  have he := unit_scaled h.e
  constructor
  · rw [read_q,squared]
    constructor
    · exact (le_div_iff₀ U_pos).mpr (by exact_mod_cast h.R.1)
    exact (div_le_iff₀ U_pos).mpr (by exact_mod_cast h.R.2)
  · rw [read_v,squared]
    exact (div_le_iff₀ U_pos).mpr (by exact_mod_cast h.V)
  · refine ⟨scaled y.w,hw.1,?_,?_⟩
    · rw [read_q]
      exact recip_check h.recip
    rw [read_v]
    apply repair (energy_check h.energy) (gm_near i)
    rw [abs_le]
    constructor <;> linarith [ha.1,ha.2,hw.1,hw.2]
  · rw [abs_of_nonneg ha.1]
    exact ha.2
  rw [angularSq,read_q,read_v,read_dot]
  apply repair (angular_check h.angular) (gm_near i)
  rw [abs_le]
  constructor <;> linarith [he.1,he.2]

theorem Observed.readings {rs : Fin 3 → Reading} {N : ℕ} {u : ℕ → Corner}
    (h : ∀ j, j ≤ N → ∀ i, ∃ y, Observed (rs i) (u j).z i y) :
    VertexReadings (l^2) c rs N (fun j ↦ readCorner (u j)) := by
  intro j hj i
  obtain ⟨s,hs⟩ := h j hj i
  exact ⟨_,_,hs.real,read_grid hs.axisGrid,read_grid hs.squareGrid⟩

end SJSUPacked
end
