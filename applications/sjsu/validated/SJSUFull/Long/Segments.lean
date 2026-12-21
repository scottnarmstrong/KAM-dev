/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Long.Sparse
public import SJSUFull.Long.VariableChain
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
Rational input for one direction. The first field checks every join
with the loose tolerance. The second requires the usual smaller error
unless the interval ends at a checkpoint.
-/

public section
noncomputable section
namespace SJSULong.Shooting
open SJSUAnalysis SJSUAnalysis.Orbital SJSUAnalysis.PlanarModel SJSURational

structure Segments (z : Point 2) (τ : Trace 2) : Prop where
  all : UniformTests Long.windows ticks 11000000000 (1/2^130) (1/2^62)
    Billion.limits Billion.primary Billion.coeff z τ
  inner : ∀ i, i < ticks → (i+1)%10000 ≠ 0 →
    JoinCheck (τ.step i) (τ.vertex i) (τ.vertex (i+1)) (1/2^224) (1/2^104)

variable {z : Point 2} {τ : Trace 2} {i : ℕ}

theorem admissible : Admissible (realLimits Billion.limits) (2/10^44) (2/10^22) := by
  rw [Billion.tolerance]
  exact billionAdmissible

theorem regime : Regime 2 (l^2) c 1 :=
  planarRegime Billion.gravitation.gravity Billion.gravitation.exact

@[expose] def jets (τ : Trace 2) (i : ℕ) := (paths τ i).jet (l^2) c

namespace Segments
variable (h : Segments z τ)
include h

theorem checked : Checked (l^2) c (readPoint z) ticks (seen τ) (paths τ)
    6 11000000000 (1/2^12) (18/2^60) (2/10^44) (2/10^22)
    (2*((1/2^130:ℚ):ℝ)) (frameUnit 2 (1/2^62)) ((1/2^130:ℚ):ℝ) := by
  have v := h.all.evidence Billion.close (x := readPoint z)
    (by rw [sub_self,norm_zero]; positivity) (by positivity) (by positivity)
  exact v.checked admissible Billion.gravitation regime.dim

theorem join (hi : i < ticks) :
    Joins (jets τ i) (seen τ i) (seen τ (i+1)) (U i) (V i) := by
  unfold U V positionBits frameBits
  split
  · have hg := (h.all.joins i hi).sound (by positivity) (by positivity) (l^2) c
    norm_num [frameUnit] at hg ⊢
    exact hg
  next he =>
    have hg := (h.inner i hi he).sound (by positivity) (by positivity) (l^2) c
    norm_num [frameUnit] at hg ⊢
    exact hg

theorem chain : VariableChain (newton (l^2) c) ticks (seen τ) (jets τ) (fun _ => 6)
    (fun _ => 11100000000) radius (2/10^44) (2/10^22) 1 U V := by
  have q := h.checked
  refine ⟨fun i hi => (q.vertices i hi).controlled inverse (by norm_num) (by norm_num),
    ?_,fun _ hi => h.join hi,fun _ hi => (bound hi.le).trans (by norm_num),fun _ hi => advance hi⟩
  intro i hi
  have hb := (q.vertices i hi.le).bound
  rw [(q.joins i hi).initial] at hb
  exact (q.steps i hi).valid regime (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hb

end Segments
end SJSULong.Shooting
end
