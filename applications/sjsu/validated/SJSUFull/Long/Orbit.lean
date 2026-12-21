/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Long.Segments
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! A solution throughout a direction with a nonuniform list of joins. -/

public section
noncomputable section
namespace SJSULong.Shooting
open SJSUAnalysis SJSUAnalysis.Orbital SJSUAnalysis.PlanarModel SJSURational

variable {z : Point 2} {τ : Trace 2} {i : ℕ} {a x : State 2}

namespace Segments
variable (h : Segments z τ)
include h

theorem inside (hs : ‖a-readPoint z‖ ≤ 1/2^224) (hx : ‖x-a‖ ≤ 1/10^31) :
    Inside (seen τ 0) x (radius 0) := by
  rw [radius,accumulation.initial]
  apply (h.chain.control 0 (Nat.zero_le _)).start
  have hh : (seen τ 0).center = readPoint z := by
    change readPoint (τ.vertex 0).z = readPoint z
    rw [h.all.initial]
  rw [hh]
  have hi := (norm_sub_le_norm_sub_add_norm_sub x a (readPoint z)).trans (add_le_add hx hs)
  exact (mul_le_mul_of_nonneg_left hi (by norm_num : (0:ℝ) ≤ 11100000000)).trans
    (by norm_num [R])

theorem forward (hs : ‖a-readPoint z‖ ≤ 1/2^224) (hx : ‖x-a‖ ≤ 1/10^31) :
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
end SJSULong.Shooting
end
