/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Polynomial.Composition
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! Interpretation of position polynomials for a configuration or a
tangent direction. The real velocity and acceleration are derivatives. -/
public section
noncomputable section
namespace SJSUPacked
open Set SJSUAnalysis SJSUAnalysis.Edge

abbrev Track := Fin 3 → Fin 2 → List Int
@[expose] def atTime (x : Track) (e : ℕ) (t : ℝ) : Configuration 2 :=
  fun i a ↦ actual (x i a) e t
@[expose] def speed (x : Track) : Track := fun i a ↦ derivative (x i a)
@[expose] def arc (x : Track) (e : ℕ) (t : ℝ) : State 2 :=
  (atTime x e t,atTime (speed x) e t)
@[expose] def point (x : Track) (e : ℕ) (i : Fin 3) : Plane :=
  fun t ↦ atTime x e t i
@[expose] def pairPoint (x : Track) (e : ℕ) (i k : Fin 3) : Plane :=
  fun t ↦ atTime x e t i - atTime x e t k
@[expose] def coded (x : Track) (i : Fin 3) : Line := fun a ↦ pack (x i a)
@[expose] def startI (x : Track) (i : Fin 3) : Line := fun a ↦ (x i a)[0]?.getD 0
@[expose] def OnGrid (x : Track) (n b : ℕ) := ∀ i a, checked (x i a) n b = true

theorem atTime_deriv (x : Track) (e : ℕ) (t : ℝ) :
    HasDerivAt (atTime x e) (atTime (speed x) e t) t := by
  apply hasDerivAt_pi.mpr
  intro i
  apply hasDerivAt_pi.mpr
  exact fun a ↦ actual_diff (x i a) e t

theorem arc_deriv (x : Track) (e : ℕ) (t : ℝ) :
    HasDerivAt (arc x e) ((arc x e t).2,atTime (speed (speed x)) e t) t :=
  (atTime_deriv x e t).prodMk (atTime_deriv (speed x) e t)

variable {x : Track}

theorem point_segment (h : OnGrid x 74 165) (i : Fin 3) :
    Segment (point x 160 i) (point (speed x) 160 i)
      (coded x i) (coded (speed x) i) (startI x i) where
  pos := fun a ↦ (Code.checked_num 160 (h i a)).cap (by decide +kernel)
  vel := fun a ↦ (Code.checked_d (n := 73) 160 (h i a)).cap (by decide +kernel)
  start := fun a ↦ actual_zero _ _
  deriv := fun a t ↦ actual_diff (x i a) 160 t

theorem point_pair (h : OnGrid x 74 165) (i k : Fin 3) :
    Segment (pairPoint x 160 i k) (pairPoint (speed x) 160 i k)
      (coded x i - coded x k) (coded (speed x) i - coded (speed x) k)
      (startI x i - startI x k) where
  pos := fun a ↦ ((Code.checked_num 160 (h i a)).sub
    (Code.checked_num 160 (h k a))).cap (by decide +kernel)
  vel := fun a ↦ ((Code.checked_d (n := 73) 160 (h i a)).sub
    (Code.checked_d (n := 73) 160 (h k a))).cap (by decide +kernel)
  start := by
    intro a
    simp only [pairPoint,atTime,startI,Pi.sub_apply,actual_zero,Int.cast_sub,sub_div]
  deriv := fun a t ↦ (actual_diff (x i a) 160 t).sub (actual_diff (x k a) 160 t)

structure Aux where
  w : List Int
  j : TwoMatrix

structure Family where
  sun : Fin 3 → Aux
  pair : Fin 3 → Fin 3 → Aux

@[expose] def family (x : Track) (p : Family) : EdgeFamily 2 where
  star i := edgePath (point x 160 i) (point (speed x) 160 i) (p.sun i).w (p.sun i).j
  pair i k := edgePath (pairPoint x 160 i k) (pairPoint (speed x) 160 i k)
      (p.pair i k).w (p.pair i k).j

structure AuxTests (d u z : Line) (m : ℤ) (star : Bool) (p : Aux) : Prop where
  w : checked p.w 72 162 = true
  j : ∀ a b, checked (p.j a b) 42 99 = true
  weight : radialProbe d u z p.w m star = true
  jac : ∀ a b, jacProbe d p.w p.j a b = true

structure EdgeProbes (x : Track) (m : ℤ) (p : Family) : Prop where
  sun : ∀ i, AuxTests (coded x i) (coded (speed x) i) (startI x i) m true (p.sun i)
  pair : ∀ i k, i ≠ k → AuxTests (coded x i - coded x k)
    (coded (speed x) i - coded (speed x) k) (startI x i - startI x k) m false (p.pair i k)

variable {κ : ℝ} {m : ℤ} {p : Family} {q : PathData 2}

theorem EdgeProbes.pass (h : EdgeProbes x m p)
    (hk : κ ∈ Icc (39:ℝ) 40) (hm : |κ - (m:ℝ)/2^160| ≤ 1/2^160)
    (hg : OnGrid x 74 165) (hx : q.center = arc x 160) :
    EdgeTests κ planarTolerance (family x p) q := by
  constructor
  · intro i
    have e := h.sun i
    simp only [nominal,hx]
    exact edge_pass (point_segment hg i) hk hm e.w e.weight e.j e.jac
  intro i k ne
  have e := h.pair i k ne
  unfold relative nominal
  rw [hx]
  exact edge_pass (point_pair hg i k) hk hm e.w e.weight e.j e.jac

end SJSUPacked
end
