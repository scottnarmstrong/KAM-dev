/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Rational.RationalJoin
public import SJSUFull.Analysis.Grid
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Rational observations. The nominal masses may be rounded dyadics. -/
public section
noncomputable section
namespace SJSURational
open Set SJSUAnalysis SJSUAnalysis.Edge SJSUAnalysis.Orbital

variable {d N : ℕ} {a : Limits} {m : ℚ} {c : Ratios} {κ : ℝ} {μ : Fin 3 → ℝ}
variable {r : Reading} {i : Fin 3} {z : Point d}

@[expose] def nominal (m : ℚ) (c : Ratios) (i : Fin 3) : ℚ := m * (1+c i)

theorem closeGM (g : Basics a m κ) (hm : MassTest κ μ (ratios c) (realLimits a))
    (small : a.mass ≤ 1/10^40) (i : Fin 3) :
    |gm κ μ i - (nominal m c i:ℝ)| ≤ 1/10^20 := by
  have sm : (a.mass:ℝ) ≤ 1/10^40 := by simpa using (Rat.cast_le (K := ℝ)).mpr small
  have hh : |μ i - (c i:ℝ)| ≤ (a.mass:ℝ) := hm.close i
  have hh' : (c i:ℝ) ∈ Icc (0:ℝ) (1/1000) := hm.approx i
  have hc : |1+(c i:ℝ)| ≤ 2 := abs_le.mpr (by constructor <;> linarith [hh'.1,hh'.2])
  have hg : |κ| ≤ 40 := abs_le.mpr ⟨by linarith [g.gravity.1],g.gravity.2⟩
  rw [nominal,gm,Rat.cast_mul,Rat.cast_add,Rat.cast_one,
    show κ*(1+μ i)-(m:ℝ)*(1+(c i:ℝ)) =
      (κ-m)*(1+(c i:ℝ))+κ*(μ i-(c i:ℝ)) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  exact (add_le_add (mul_le_mul (g.near.trans sm) hc (abs_nonneg _) (by norm_num))
    (mul_le_mul hg (hh.trans sm) (abs_nonneg _) (by norm_num))).trans (by norm_num)

@[expose] def squared (z : Point d) (k : Fin 2) (i : Fin 3) : ℚ :=
  ∑ j : Fin d, z (k,i,j)^2
@[expose] def scalar (z : Point d) (i : Fin 3) : ℚ :=
  ∑ j : Fin d, z (0,i,j)*z (1,i,j)
@[expose] def onGrid (g : Grid) (r : ℚ) : Prop :=
  r ∈ Icc ((g.low : ℚ)/2^48) (((g.high : ℚ)+1)/2^48)

structure Sample where
  w : ℚ
  η : ℚ
  ψ : ℚ

structure Observed (r : Reading) (z : Point d) (i : Fin 3) (f : ℚ) (y : Sample) : Prop where
  position : squared z 0 i ∈ Icc (16:ℚ) 1089
  speed : squared z 1 i ≤ 49
  recip : y.w ∈ Icc (0:ℚ) 1
  axis : y.η ∈ Icc (0:ℚ) 1
  ecc : y.ψ ∈ Icc (0:ℚ) 1
  reciprocal : |squared z 0 i*y.w^2-1| ≤ 1/10^14
  energy : |f*(y.η-2*y.w)+squared z 1 i| ≤ 1/10^15
  angular : |f*(y.ψ-1)+(squared z 0 i*squared z 1 i-scalar z i^2)*y.η| ≤ 1/10^15
  inverseGrid : onGrid r.inverse y.η
  squareGrid : onGrid r.square y.ψ

theorem onGrid.contains {g : Grid} {r : ℚ} (h : onGrid g r) : g.contains (r:ℝ) := by
  constructor
  · simpa using (Rat.cast_le (K := ℝ)).mpr h.1
  simpa using (Rat.cast_le (K := ℝ)).mpr h.2

theorem repair {κ g x b : ℝ} (h : |g*x+b| ≤ 1/10^15)
    (hu : |κ-g| ≤ 1/10^20) (hx : |x| ≤ 2) :
    |κ*x+b| ≤ 1/10^14 := by
  rw [show κ*x+b = g*x+b+(κ-g)*x by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul]
  exact (add_le_add h (mul_le_mul hu hx (abs_nonneg _) (by norm_num))).trans (by norm_num)

theorem read_q (z : Point d) (i : Fin 3) :
    sqLen ((readPoint z).1 i) = (squared z 0 i:ℝ) := by
  simp only [sqLen,readPoint,squared,Rat.cast_sum,Rat.cast_pow]
theorem read_v (z : Point d) (i : Fin 3) :
    sqLen ((readPoint z).2 i) = (squared z 1 i:ℝ) := by
  simp only [sqLen,readPoint,squared,Rat.cast_sum,Rat.cast_pow]
theorem read_dot (z : Point d) (i : Fin 3) :
    dot ((readPoint z).1 i) ((readPoint z).2 i) = (scalar z i:ℝ) := by
  simp only [dot,readPoint,scalar,Rat.cast_sum,Rat.cast_mul]

theorem Observed.real {f : ℚ} {y : Sample} {γ : ℝ} (h : Observed r z i f y)
    (near : |γ-(f:ℝ)| ≤ 1/10^20) :
    Observation γ ((readPoint z).1 i) ((readPoint z).2 i) (y.η:ℝ) (y.ψ:ℝ) := by
  have hw := (Rat.cast_nonneg (K := ℝ)).mpr h.recip.1
  have ha := (Rat.cast_nonneg (K := ℝ)).mpr h.axis.1
  have he := (Rat.cast_nonneg (K := ℝ)).mpr h.ecc.1
  have hw' : (y.w:ℝ) ≤ 1 := by simpa using (Rat.cast_le (K := ℝ)).mpr h.recip.2
  have ha' : (y.η:ℝ) ≤ 1 := by simpa using (Rat.cast_le (K := ℝ)).mpr h.axis.2
  have he' : (y.ψ:ℝ) ≤ 1 := by simpa using (Rat.cast_le (K := ℝ)).mpr h.ecc.2
  constructor
  · rw [read_q]
    constructor
    · simpa using (Rat.cast_le (K := ℝ)).mpr h.position.1
    simpa using (Rat.cast_le (K := ℝ)).mpr h.position.2
  · rw [read_v]
    simpa using (Rat.cast_le (K := ℝ)).mpr h.speed
  · refine ⟨y.w,hw,?_,?_⟩
    · rw [read_q]
      simpa using (Rat.cast_le (K := ℝ)).mpr h.reciprocal
    rw [read_v]
    apply repair _ near
    · rw [abs_le]
      constructor <;> linarith only [ha,ha',hw,hw']
    simpa using (Rat.cast_le (K := ℝ)).mpr h.energy
  · rw [abs_of_nonneg ha]
    exact ha'
  rw [angularSq,read_q,read_v,read_dot]
  apply repair _ near
  · rw [abs_le]
    constructor <;> linarith only [he,he']
  simpa using (Rat.cast_le (K := ℝ)).mpr h.angular

end SJSURational
end
