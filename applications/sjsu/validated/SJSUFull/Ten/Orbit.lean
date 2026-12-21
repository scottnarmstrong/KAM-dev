/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SJSUFull.Ten.Boundary
public import SJSUFull.Long.VariableChain
public import SJSUFull.Replay.RestartStable
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
Physical existence, uniqueness and bounds on every closed subinterval of
a successful path. The path length may be any prefix up to forty million
quarter-year steps.
-/
public section
noncomputable section
namespace SJSUReplay.Ten.Ready
open SJSUAnalysis SJSUAnalysis.PlanarModel SJSUAnalysis.Orbital
open SJSUPacked
open SJSULong (VariableChain)

variable {a : Series} {n i : Nat} {rev : Bool} (h : Ready a rev n)
variable {x₀ z : Phase}
include h

theorem data (hi : i < n) :
    ∃ b, PathTests (l^2) m tenMillionTolerance b (SJSUPacked.path (a.jet i).data) := by
  obtain ⟨_,hv,_⟩ := h.path i hi
  rw [← mass_matches]
  exact ⟨_,(interval_pass hv).2.valid masses.gm solar_matches mass_size⟩

theorem check (hi : i < n) :
    Valid (jets a i) (newton (l^2) c) (2/10^36) (2/10^18) 1 6 := by
  obtain ⟨_,hp⟩ := h.data hi
  have hc : Controlled (values a i) 6 111000000 := control (h.good i hi.le)
  have hf := hc.bound
  rw [(h.join hi).initial] at hf
  have reg := planarRegime tenMasses.gravity tenMasses.exact
  exact (hp.residuals tenMillionAdmissible tenMasses reg.dim).valid reg
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hc.B_nonneg hf

theorem chain (hn : n ≤ ticks) :
    VariableChain (newton (l^2) c) n (values a) (jets a) (fun _ => 6)
      (fun _ => 111000000) radius (2/10^36) (2/10^18) 1 U V := by
  exact ⟨fun i hi => control (h.good i hi),fun _ => h.check,fun _ => h.join,
    fun _ hi => (bound (hi.le.trans hn)).trans (by norm_num),
    fun _ hi => advance (hi.trans_le hn)⟩

theorem inside (hs : ‖z-readPoint (SJSUReplay.initial rev) 160‖ ≤ 1/2^160)
    (hx : ‖x₀-z‖ ≤ 1/10^25) : Inside (values a 0) x₀ (radius 0) := by
  have hc : Controlled (values a 0) 6 111000000 := control (h.good 0 (Nat.zero_le _))
  apply hc.start
  have eq : (values a 0).center = readPoint (SJSUReplay.initial rev) 160 := by
    change readPoint (a.node 0).z 160 = _
    rw [h.start]
  rw [eq,radius,accumulation.initial]
  have hi := (norm_sub_le_norm_sub_add_norm_sub x₀ z _).trans (add_le_add hx hs)
  exact (mul_le_mul_of_nonneg_left hi (by norm_num : (0:ℝ) ≤ 111000000)).trans
    (by norm_num [firstRadius])

theorem forward (hp : 0 < n) (hn : n ≤ ticks) (h₀ : Inside (values a 0) x₀ (radius 0)) :
    ForwardEnclosed (l^2) c x₀ (years n) n (values a) := by
  obtain ⟨x,hx,dx,un,hv,pos⟩ := (h.chain hn).confinement h₀
  refine ⟨x,hx,dx,un,?_,fun i hi => (hv i hi).trans (bound (hi.trans hn))⟩
  intro t ht
  obtain ⟨k,hk,s,hs,rfl⟩ := locate hp ht
  obtain ⟨_,hb⟩ := h.data hk
  apply (hb.edges.distance tenMillionAdmissible hs).apart (by decide) |>.of_near
  apply le_trans (pos k hk s hs)
  unfold ell
  linarith only [bound (hk.le.trans hn)]

end SJSUReplay.Ten.Ready
end
