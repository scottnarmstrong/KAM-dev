/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Rational.RationalPoly
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The squared distance and inverse-cube weight can have independent
degrees. All the tests clear denominators of rational expressions. -/
public section
noncomputable section
namespace SJSURational
open Set Polynomial SJSUAnalysis SJSUAnalysis.Edge

structure Auxiliary (d : ℕ) where
  S : Poly
  W : Poly
  J : Fin d → Fin d → Poly

variable {d : ℕ} {a : Limits} {m L : ℚ} {κ t : ℝ} {x : Line d} {b : Auxiliary d}

@[expose] def excursion (s : Poly) := size (s - C (s.eval 0))

structure RadialTest (a : Limits) (m L : ℚ) (x : Line d) (b : Auxiliary d) : Prop where
  lower : L ≤ b.S.eval 0 - excursion b.S
  upper : b.S.eval 0 + excursion b.S ≤ 1536
  close : size (b.S - square x) ≤ a.square
  positive : 0 ≤ b.W.eval 0
  initial : |(b.S.eval 0)^3*(b.W.eval 0)^2-m^2| + 81*a.mass ≤ a.initial
  residual : size (2*b.S*derivative b.W + 3*derivative b.S*b.W) ≤ a.differential

@[expose] def radial (b : Auxiliary d) : Radial.Functions :=
  ⟨fun t ↦ value t b.S,fun t ↦ value t b.W,
   fun t ↦ value t (derivative b.S),fun t ↦ value t (derivative b.W)⟩

theorem at_zero (p : Poly) : value 0 p = ((p.eval 0:ℚ):ℝ) := by
  simpa only [Rat.cast_zero] using at_rat p 0

theorem rad_initial (h : RadialTest a m L x b) (near : |κ - m| ≤ (a.mass:ℝ))
    (hk : κ ∈ Icc (39:ℝ) 40) (small : a.mass ≤ 1) :
    |(value 0 b.S)^3*(value 0 b.W)^2-κ^2| ≤ (a.initial:ℝ) := by
  have hh := (Rat.cast_le (K := ℝ)).mpr h.initial
  push_cast at hh
  have hs : (a.mass:ℝ) ≤ 1 := by exact_mod_cast small
  have hd : |(m:ℝ)^2-κ^2| ≤ 81*a.mass := by
    rw [sq_sub_sq,abs_mul,abs_sub_comm]
    have hm : |(m:ℝ)+κ| ≤ 81 := by
      rw [abs_le]
      constructor <;> linarith only [hk.1,hk.2,hs,(abs_le.mp near).1,(abs_le.mp near).2]
    exact mul_le_mul hm near (abs_nonneg _) (by norm_num)
  rw [at_zero,at_zero]
  exact (abs_sub_le _ ((m:ℝ)^2) _).trans ((add_le_add (le_refl _) hd).trans hh)

theorem RadialTest.sound (h : RadialTest a m L x b) (near : |κ - m| ≤ (a.mass:ℝ))
    (hk : κ ∈ Icc (39:ℝ) 40) (small : a.mass ≤ 1) :
    Radial.Tests κ (atLine x) (radial b) L a.initial a.differential a.square := by
  refine ⟨?_,?_,?_,rad_initial h near hk small,fun t _ ↦ b.S.hasDerivAt_aeval t,
    fun t _ ↦ b.W.hasDerivAt_aeval t,?_⟩
  · intro t ht
    have hh := size_bound (b.S - C (b.S.eval 0)) ht
    rw [show value t (b.S - C (b.S.eval 0)) =
        value t b.S - ((b.S.eval 0:ℚ):ℝ) from by
          rw [value,map_sub]; exact congrArg (value t b.S - ·) (at_constant _)] at hh
    have hl := (Rat.cast_le (K := ℝ)).mpr h.lower
    have hu := (Rat.cast_le (K := ℝ)).mpr h.upper
    unfold excursion at hl hu
    push_cast at hl hu
    change value t b.S ∈ Icc (L:ℝ) 1536
    constructor <;> linarith only [hl,hu,(abs_le.mp hh).1,(abs_le.mp hh).2]
  · intro t ht
    have hh := (size_bound _ ht).trans ((Rat.cast_le (K := ℝ)).mpr h.close)
    rw [value,map_sub,← value,← value,sq] at hh
    exact hh
  · change 0 ≤ value 0 b.W
    rw [at_zero]
    exact_mod_cast h.positive
  intro t ht
  have hh := (size_bound _ ht).trans ((Rat.cast_le (K := ℝ)).mpr h.residual)
  simp only [value,map_add,map_mul,map_ofNat] at hh
  exact hh

end SJSURational
end
