/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Rational.RationalField
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Local polynomial data, including all columns of the derivative.
Only rational expressions occur in the numerical conditions. -/
public section
noncomputable section
namespace SJSURational
open Set Polynomial SJSUAnalysis
variable {d : ℕ} {a : Limits} {m r : ℚ} {κ t : ℝ} {x y : Orbit d}

@[expose] def channel (x : Orbit d) (r : ℚ) : Prop :=
  ∀ i j, size (x i j) ≤ r

theorem channel.read_bound (h : channel x r) (hr : 0 ≤ r) (ht : t ∈ window) :
    ‖read x t‖ ≤ (r:ℝ) := by
  apply config_bound (Rat.cast_nonneg.mpr hr)
  exact fun i j ↦ (size_bound _ ht).trans (Rat.cast_le.mpr (h i j))

theorem channel.residual (h : channel (x-y) r) (hr : 0 ≤ r) (ht : t ∈ window) :
    ‖read x t-read y t‖ ≤ (r:ℝ) := by
  rw [← show read (x-y) t = read x t-read y t from
    funext fun i ↦ signed_line (x i) (y i)]
  exact h.read_bound hr ht

theorem applyJ_add (b : Auxiliary d) (s : ℝ) (u v : Edge.Vec d) :
    applyJ b s (u+v) = applyJ b s u + applyJ b s v := by
  funext i
  simp only [applyJ,Pi.add_apply,mul_add,Finset.sum_add_distrib]

theorem applyJ_smul (b : Auxiliary d) (s r : ℝ) (u : Edge.Vec d) :
    applyJ b s (r • u) = r • applyJ b s u := by
  funext i
  simp only [applyJ,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_left_comm r]

@[expose] def tangentMap (p : Auxiliaries d) (c : Ratios) (t : ℝ) :
    Configuration d →ₗ[ℝ] Configuration d where
  toFun := fun u ↦ assemble (ratios c) (fun i ↦ applyJ (p.sun i) t (u i))
    (fun i k ↦ applyJ (p.pair i k) t (u i-u k))
  map_add' := by
    intro u v
    rw [← assemble_add]
    congr 1
    · funext i
      simp only [Pi.add_apply,applyJ_add]
    funext i k
    simp only [Pi.add_apply,add_sub_add_comm,applyJ_add]
  map_smul' := by
    intro r u
    rw [RingHom.id_apply,← assemble_smul]
    congr 1
    · funext i
      simp only [Pi.smul_apply,applyJ_smul]
    funext i k
    simp only [Pi.smul_apply,← smul_sub,applyJ_smul]

theorem tangent_sum (p : Auxiliaries d) (c : Ratios) (t : ℝ)
    (z : Label d → Configuration d) (w : State d) :
    approximateTangent (family p) (ratios c) t (combine z w) =
    combine (fun i ↦ approximateTangent (family p) (ratios c) t (z i)) w := by
  change tangentMap p c t (combine z w) = combine (fun i ↦ tangentMap p c t (z i)) w
  simp only [combine,map_sum,map_smul]

structure Local (d : ℕ) where
  q : Orbit d
  y : Plan d
  edges : Auxiliaries d
  columnLimit : ℚ

structure PathCheck (a : Limits) (m : ℚ) (c : Ratios) (b : Local d) : Prop where
  edges : EdgeChecks a m b.q b.edges
  center : channel (build c b.edges b.q mulW - speed (speed b.q)) a.center
  position : ∀ i, channel (b.y i) 11
  variation : ∀ i, channel (build c b.edges (b.y i) mulJ - speed (speed (b.y i))) b.columnLimit
  sizePosition : (6*d:ℚ)*11 ≤ a.position
  sizeFrame : (6*d:ℚ)*b.columnLimit ≤ a.frame
  nonnegative : 0 ≤ b.columnLimit

structure Basics (a : Limits) (m : ℚ) (κ : ℝ) : Prop where
  near : |κ-m| ≤ (a.mass:ℝ)
  gravity : κ ∈ Icc (39:ℝ) 40
  small : a.mass ≤ 1
  jacobian : 0 ≤ a.jacobian
  center : 0 ≤ a.center

theorem PathCheck.sound {c : Ratios} {b : Local d} (h : PathCheck a m c b)
    (ok : Basics a m κ) :
    PathTests κ (ratios c) (realLimits a) (family b.edges) (stepPath b.q b.y) := by
  refine ⟨fun t _ ↦ (arc_deriv b.q t).hasDerivWithinAt,?_,
    fun t _ w ↦ (step_deriv b.q b.y t w).hasDerivWithinAt,
    h.edges.sound ok.near ok.gravity ok.small ok.jacobian _,?_,?_,?_⟩
  · exact fun t _ ↦ (read_deriv (speed (speed b.q)) t).continuousAt.continuousWithinAt
  · intro t ht
    rw [← build_force]
    exact h.center.residual ok.center ht
  · intro t ht w
    change ‖(combine (fun i ↦ arc (b.y i) t) w).1‖ ≤ _
    rw [combine_fst]
    have hn := (Rat.cast_le (K := ℝ)).mpr h.sizePosition
    push_cast at hn
    apply (combined_bound (z := fun i ↦ read (b.y i) t) (r := 11) _ w).trans
    · exact mul_le_mul_of_nonneg_right hn (norm_nonneg w)
    intro i
    simpa using (h.position i).read_bound (by norm_num) ht
  intro t ht w
  change ‖approximateTangent (family b.edges) (ratios c) t
    (combine (fun i ↦ arc (b.y i) t) w).1 -
    combine (fun i ↦ read (speed (speed (b.y i))) t) w‖ ≤ _
  rw [combine_fst,tangent_sum,combined_sub]
  have hn := (Rat.cast_le (K := ℝ)).mpr h.sizeFrame
  push_cast at hn
  apply (combined_bound (r := (b.columnLimit:ℝ)) _ w).trans
  · exact mul_le_mul_of_nonneg_right hn (norm_nonneg _)
  intro i
  have hh := (h.variation i).residual h.nonnegative ht
  rw [build_tangent] at hh
  exact hh

end SJSURational
end
