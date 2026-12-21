/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Long.HighCharges
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
Rational input for one direction. The first field checks every join
with the loose tolerance. The second requires the usual smaller error
unless the interval ends at a checkpoint. Here the inverse cap is ten
times the duration in years. Both time directions require full traces.
-/

public section
noncomputable section
namespace SJSULong.TenBillion.Pieces
open SJSUAnalysis SJSUAnalysis.Orbital SJSUAnalysis.PlanarModel SJSURational
open SJSUAnalysis.Canonical
open SJSULong.Shooting (jets regime glueDirections)

structure Segments (z : Point 2) (τ : Trace 2) : Prop where
  all : UniformTests Long.windows ticks 100000000000 (1/2^144) (1/2^69)
    Billion.limits Billion.primary Billion.coeff z τ
  inner : ∀ i, i < ticks → (i+1)%10000 ≠ 0 →
    JoinCheck (τ.step i) (τ.vertex i) (τ.vertex (i+1)) (1/2^224) (1/2^104)

variable {z : Point 2} {τ : Trace 2} {i : ℕ} {a x : State 2}

namespace Segments
variable (h : Segments z τ)
include h

theorem checked : Checked (l^2) c (readPoint z) ticks (seen τ) (paths τ)
    6 100000000000 (1/2^12) (18/2^60) (522/10^48) (767/10^25)
    (2*((1/2^144:ℚ):ℝ)) (frameUnit 2 (1/2^69)) ((1/2^144:ℚ):ℝ) := by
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
    (fun _ => 101000000000) radius (522/10^48) (767/10^25) 1 U V := by
  have q := h.checked
  refine ⟨fun i hi => (q.vertices i hi).controlled inverse (by norm_num) (by norm_num),
    ?_,fun _ hi => h.join hi,fun _ hi => (bound hi.le).trans (by norm_num),fun _ hi => advance hi⟩
  intro i hi
  have hb := (q.vertices i hi.le).bound
  rw [(q.joins i hi).initial] at hb
  exact (q.steps i hi).valid regime (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hb

theorem inside (hs : ‖a-readPoint z‖ ≤ 1/2^224) (hx : ‖x-a‖ ≤ 1/10^34) :
    Inside (seen τ 0) x (radius 0) := by
  rw [radius,accumulation.initial]
  apply (h.chain.control 0 (Nat.zero_le _)).start
  have hh : (seen τ 0).center = readPoint z := by
    change readPoint (τ.vertex 0).z = readPoint z
    rw [h.all.initial]
  rw [hh]
  have hi := (norm_sub_le_norm_sub_add_norm_sub x a (readPoint z)).trans (add_le_add hx hs)
  exact (mul_le_mul_of_nonneg_left hi (by norm_num : (0:ℝ) ≤ 101000000000)).trans
    (by norm_num [R])

theorem forward (hs : ‖a-readPoint z‖ ≤ 1/2^224) (hx : ‖x-a‖ ≤ 1/10^34) :
    ForwardEnclosed (l^2) c x (years ticks) ticks (seen τ) := by
  obtain ⟨p,hp,dp,un,hv,pos⟩ := h.chain.confinement (h.inside hs hx)
  refine ⟨p,hp,dp,un,?_,fun i hi => (hv i hi).trans (bound hi)⟩
  intro t ht
  obtain ⟨k,hk,s,hs,rfl⟩ := locate (by decide : 0 < ticks) ht
  apply (h.checked.separation (by decide) k hk s hs).of_near
  apply le_trans (pos k hk s hs)
  unfold ell
  linarith only [bound hk.le]

theorem readings : VertexReadings (l^2) c Long.windows ticks (seen τ) :=
  h.all.readings Billion.close Billion.gravitation (by norm_num [Billion.limits])

end Segments

@[expose] def Sparse : Prop :=
  ∃ τ τ' : Trace 2, Segments Billion.epoch τ ∧ Segments (reversePoint Billion.epoch) τ'

theorem stability (h : Sparse) {x : State 2} (hx : ‖x-center‖ ≤ 1/10^34) :
    Stable (l^2) c x (-(years ticks)) (years ticks) Long.bands := by
  obtain ⟨τ,τ',p,q⟩ := h
  have b : ‖flip center-readPoint (reversePoint Billion.epoch)‖ ≤ 1/2^224 := by
    rw [reverse_read,flip_dist]
    exact Billion.accurate
  have d : ‖flip x-flip center‖ ≤ 1/10^34 := by rwa [flip_dist]
  have both := glueDirections (p.forward Billion.accurate hx) (q.forward b d)
  exact stable both (by decide) solar.physical (solar.sufficient Long.adequate) Long.finalAllowed
    (p.readings.nodes (by decide) solar.physical Long.bandsFit)
    (q.readings.nodes (by decide) solar.physical Long.bandsFit)

theorem sparse {z : Phase 2} (h : Sparse) (hx : ‖input l μ ν z-center‖ ≤ 1/10^34) :
    PlanarBridge.FourBody ν μ z (l*(-10000000000)) (l*10000000000) Long.bands
      PlanarBridge.longFloors := by
  simpa only [Result,show years ticks = 10000000000 by norm_num [years,ticks]]
    using result (by decide) (stability h hx)

theorem sparseExact (h : Sparse) :
    PlanarBridge.FourBody ν μ (fromPhysical l ν c center) (l*(-10000000000)) (l*10000000000)
      Long.bands PlanarBridge.longFloors := by
  apply sparse h
  rw [physical_inverse scaling,sub_self,norm_zero]
  norm_num

end SJSULong.TenBillion.Pieces
end
