/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Polynomial.PackedPass
public import SJSUFull.Analysis.Grid
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Exact dyadic probes for the osculating elements. All nominal squares
and dot products are formed before rounding. -/
public section
noncomputable section
namespace SJSUPacked
open Set SJSUAnalysis SJSUAnalysis.Edge SJSUAnalysis.Orbital SJSUAnalysis.PlanarModel

@[expose] def Z : ℤ := 2^160
@[expose] def U : ℤ := Z*Z
@[expose] def D : ℤ := 2^96
@[expose] def scaled (a : ℤ) := (a:ℝ)/(D:ℝ)
@[expose] def squared (a : ℤ) := (a:ℝ)/(U:ℝ)

theorem Z_pos : 0 < (Z:ℝ) := by norm_num [Z]
theorem U_pos : 0 < (U:ℝ) := by rw [U,Int.cast_mul]; exact mul_pos Z_pos Z_pos
theorem D_pos : 0 < (D:ℝ) := by norm_num [D]

@[expose] def nominalGM (i : Fin 3) := solarI * (Z + massesI i)
@[expose] def squareAt (z : PointI) (b : Fin 2) (i : Fin 3) :=
  z (b,i,0) ^ 2 + z (b,i,1) ^ 2
@[expose] def dotAt (z : PointI) (i : Fin 3) :=
  z (0,i,0)*z (1,i,0) + z (0,i,1)*z (1,i,1)

theorem read_square (x y : ℤ) :
    ((x:ℝ)/2^160)^2 + ((y:ℝ)/2^160)^2 = squared (x^2 + y^2) := by
  rw [squared,Int.cast_add,Int.cast_pow,Int.cast_pow,U,Int.cast_mul,Z,
    Int.cast_pow,Int.cast_ofNat,div_pow,div_pow,← add_div,sq ((2:ℝ)^160)]

theorem read_q (z : PointI) (i : Fin 3) :
    sqLen ((readPoint z 160).1 i) = squared (squareAt z 0 i) := by
  rw [sqLen,Fin.sum_univ_two]
  exact read_square _ _

theorem read_v (z : PointI) (i : Fin 3) :
    sqLen ((readPoint z 160).2 i) = squared (squareAt z 1 i) := by
  rw [sqLen,Fin.sum_univ_two]
  exact read_square _ _

theorem read_dot (z : PointI) (i : Fin 3) :
    dot ((readPoint z 160).1 i) ((readPoint z 160).2 i) = squared (dotAt z i) := by
  rw [dot,Fin.sum_univ_two,dotAt,squared,Int.cast_add,Int.cast_mul,Int.cast_mul,U,
    Int.cast_mul,Z,Int.cast_pow,Int.cast_ofNat]
  simp only [readPoint,div_mul_div_comm,add_div]

theorem gm_near (i : Fin 3) : |gm (l^2) c i - squared (nominalGM i)| ≤ 1/10^20 := by
  have eq : squared (nominalGM i) = (solarI:ℝ)/2^160 * (1+m i) := by
    rw [squared,nominalGM,Int.cast_mul,Int.cast_add,U,Int.cast_mul,Z,Int.cast_pow,
      Int.cast_ofNat,← mass_matches,mass]
    field_simp
  have qm : |c i - m i| ≤ 1/2^160 := masses.close i
  have h₁ : |1+m i| ≤ 2 := by
    rw [abs_le]
    constructor <;> linarith [(masses.approx i).1,(masses.approx i).2]
  have h₂ : |l^2| ≤ 40 := by rw [abs_of_nonneg (sq_nonneg _)]; exact masses.gm.2
  rw [eq,gm,show l^2*(1+c i) - (solarI:ℝ)/2^160*(1+m i) =
    l^2*(c i-m i) + (l^2 - (solarI:ℝ)/2^160)*(1+m i) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  exact (add_le_add (mul_le_mul h₂ qm (abs_nonneg _) (by norm_num))
    (mul_le_mul solar_matches h₁ (abs_nonneg _) (by norm_num))).trans (by norm_num)

@[expose] def tinyI (a b : ℤ) := |a| *10^15 ≤ b

theorem tiny {a b : ℤ} (hb : 0 < (b:ℝ)) (h : tinyI a b) :
    |(a:ℝ)/(b:ℝ)| ≤ 1/10^15 := by
  rw [abs_div,abs_of_pos hb,div_le_div_iff₀ hb (by norm_num),one_mul]
  unfold tinyI at h
  exact_mod_cast h

@[expose] def OnGrid48 (g : Grid) (a : ℤ) :=
  (g.low:ℤ)*2^48 ≤ a ∧ a ≤ ((g.high:ℤ)+1)*2^48

theorem read_grid {g : Grid} {a : ℤ} (h : OnGrid48 g a) : g.contains (scaled a) := by
  have h₁ : (g.low:ℝ)*2^48 ≤ a := by exact_mod_cast h.1
  have h₂ : (a:ℝ) ≤ ((g.high:ℝ)+1)*2^48 := by exact_mod_cast h.2
  have H : (D:ℝ) = 2^48*2^48 := by norm_num [D]
  rw [Grid.contains,scaled,H,← div_div,Set.mem_Icc]
  constructor
  · exact div_le_div_of_nonneg_right ((le_div_iff₀ (by norm_num)).mpr h₁) (by norm_num)
  exact div_le_div_of_nonneg_right ((div_le_iff₀ (by norm_num)).mpr h₂) (by norm_num)

end SJSUPacked
end
