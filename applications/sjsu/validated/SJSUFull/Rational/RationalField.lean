/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Rational.RationalColumns
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! Assemble the rational force and all columns of its linearization. -/
public section
noncomputable section
namespace SJSURational
open Set Polynomial SJSUAnalysis SJSUAnalysis.Edge
variable {d : ℕ} {a : Limits} {m : ℚ} {κ t : ℝ} {x : Orbit d}

structure Auxiliaries (d : ℕ) where
  sun : Fin 3 → Auxiliary d
  pair : Fin 3 → Fin 3 → Auxiliary d

@[expose] def family (p : Auxiliaries d) : EdgeFamily d :=
  ⟨fun i ↦ data (p.sun i),fun i k ↦ data (p.pair i k)⟩

structure EdgeChecks (a : Limits) (m : ℚ) (x : Orbit d) (p : Auxiliaries d) : Prop where
  star : ∀ i, EdgeCheck a m (121/6) (x i) (p.sun i)
  pair : ∀ i j, i ≠ j → EdgeCheck a m 5 (x i-x j) (p.pair i j)

theorem EdgeChecks.sound {p : Auxiliaries d} (h : EdgeChecks a m x p)
    (near : |κ - m| ≤ (a.mass:ℝ)) (hk : κ ∈ Icc (39:ℝ) 40) (small : a.mass ≤ 1)
    (hj : 0 ≤ a.jacobian) (y : Plan d) :
    EdgeTests κ (realLimits a) (family p) (stepPath x y) := by
  constructor
  · intro i
    have hh := (h.star i).sound near hk small hj
    push_cast at hh
    exact hh
  intro i j ne
  have hh := (h.pair i j ne).sound near hk small hj
  rw [show atLine (x i-x j) = relative (stepPath x y) i j from funext fun _ ↦ signed_line _ _] at hh
  push_cast at hh
  exact hh

@[expose] def ratios (c : Ratios) (i : Fin 3) : ℝ := c i
@[expose] def mulJ (b : Auxiliary d) (u : Line d) : Line d :=
  fun i ↦ ∑ j, b.J i j * u j
@[expose] def mulW (b : Auxiliary d) (u : Line d) : Line d :=
  fun i ↦ b.W * u i
@[expose] def build (c : Ratios) (p : Auxiliaries d) (x : Orbit d)
    (f : Auxiliary d → Line d → Line d) : Orbit d :=
  fun i r ↦ -f (p.sun i) (x i) r -
    (∑ j, C (c j)*f (p.sun j) (x j) r) -
    ∑ j ∈ Finset.univ.erase i, C (c j)*f (p.pair i j) (x i-x j) r

theorem build_read (c : Ratios) (p : Auxiliaries d) (x : Orbit d)
    (f : Auxiliary d → Line d → Line d) (t : ℝ) :
    read (build c p x f) t =
      assemble (ratios c) (fun i ↦ atLine (f (p.sun i) (x i)) t)
        (fun i j ↦ atLine (f (p.pair i j) (x i-x j)) t) := by
  funext i r
  simp only [build,read,atLine,value,map_sub,map_neg,map_sum,map_mul,aeval_C,
    assemble,Pi.sub_apply,Pi.neg_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,ratios]
  rfl

theorem build_force (c : Ratios) (p : Auxiliaries d) (x : Orbit d) (y : Plan d) (t : ℝ) :
    read (build c p x mulW) t =
      approximateForce (family p) (ratios c) (stepPath x y) t := by
  rw [build_read,approximateForce]
  have hw (b : Auxiliary d) (z : Line d) :
      atLine (mulW b z) t = value t b.W • atLine z t := by
    funext i
    simp only [atLine,mulW,value,map_mul,Pi.smul_apply,smul_eq_mul]
  simp only [hw,signed_line]
  rfl

theorem build_tangent (c : Ratios) (p : Auxiliaries d) (x : Orbit d) (t : ℝ) :
    read (build c p x mulJ) t =
      approximateTangent (family p) (ratios c) t (read x t) := by
  rw [build_read,approximateTangent]
  have hj (b : Auxiliary d) (z : Line d) :
      atLine (mulJ b z) t = applyJ b t (atLine z t) := by
    funext i
    simp only [atLine,mulJ,value,map_sum,map_mul,applyJ]
  simp only [hj,signed_line]
  rfl

end SJSURational
end
