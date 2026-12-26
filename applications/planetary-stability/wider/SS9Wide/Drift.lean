/-
Copyright (c) 2026. All rights reserved.
-/
module
public import SS9Wide.Elements
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Signed changes of energy and shape

In all the rate formulas the central force cancels exactly. The SS9
definition of disturbing uses the sign opposite to the perturbing
acceleration, so the reciprocal-axis work term has a positive sign.
-/
@[expose] public section
noncomputable section
namespace SS9Wide.Elements
open SS9 SS9.Edge SS9.Data SS9.ExtendedAxis

def workRate (i : Fin 9) (x : State 3) : ℝ :=
  2 * dot (x.2 i) (disturbing x.1 i) / mu i

def torqueRate (i : Fin 9) (x : State 3) : ℝ :=
  2 * (dot (x.1 i) (x.2 i) * dot (x.1 i) (disturbing x.1 i) -
    sqLen (x.1 i) * dot (x.2 i) (disturbing x.1 i))

def sizeRate (i : Fin 9) (x : State 3) : ℝ := standard i * workRate i x

def shapeRate (i : Fin 9) (x : State 3) : ℝ :=
  -(workRate i x * angular i x + alpha i x * torqueRate i x) / mu i

variable {u : ℝ → State 3} {t : ℝ}

theorem mixed_derivative {q v : ℝ → Vec 3} {a : Vec 3}
    (dq : HasDerivAt q (v t) t) (dv : HasDerivAt v a t) :
    HasDerivAt (fun s ↦ dot (q s) (v s)) (sqLen (v t) + dot (q t) a) t := by
  unfold dot sqLen
  rw [← Finset.sum_add_distrib]
  apply HasDerivAt.fun_sum
  intro i _
  convert (hasDerivAt_pi.mp dq i).mul (hasDerivAt_pi.mp dv i) using 1
  ring

theorem same (q : Vec 3) : dot q q = sqLen q := by
  simp only [dot,sqLen,pow_two]

theorem angular_derivative (i : Fin 9)
    (d : HasDerivAt u ((u t).2,acceleration (u t).1) t) :
    HasDerivAt (fun s ↦ angular i (u s)) (torqueRate i (u t)) t := by
  have q : HasDerivAt (fun s ↦ (u s).1) (u t).2 t :=
    (ContinuousLinearMap.fst ℝ (Configuration 3) (Configuration 3)).hasFDerivAt.comp_hasDerivAt t d
  have v : HasDerivAt (fun s ↦ (u s).2) (acceleration (u t).1) t :=
    (ContinuousLinearMap.snd ℝ (Configuration 3) (Configuration 3)).hasFDerivAt.comp_hasDerivAt t d
  have dq := hasDerivAt_pi.mp q i
  have dv := hasDerivAt_pi.mp v i
  have mixed := mixed_derivative dq dv
  convert ((sq_deriv dq).mul (sq_deriv dv)).sub (mixed.pow 2) using 1
  · rfl
  · simp only [torqueRate,dot_accel,same]
    ring

theorem energy_derivative (i : Fin 9)
    (d : HasDerivAt u ((u t).2,acceleration (u t).1) t)
    (pos : 0 < len ((u t).1 i)) :
    HasDerivAt (fun s ↦ energy i (u s)) (sizeRate i (u t)) t :=
  (alpha_deriv i d pos).const_mul _

theorem eccentricity_derivative (i : Fin 9)
    (d : HasDerivAt u ((u t).2,acceleration (u t).1) t)
    (pos : 0 < len ((u t).1 i)) :
    HasDerivAt (fun s ↦ eccentricitySq i (u s)) (shapeRate i (u t)) t := by
  have a := (alpha_deriv i d pos).mul (angular_derivative i d)
  convert (hasDerivAt_const t (1:ℝ)).sub (a.div_const (mu i)) using 1
  · rfl
  · unfold shapeRate workRate
    ring

end SS9Wide.Elements
end
end
