/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SJSUFull.TenGyr.Boundary
public import SJSUFull.Long.VariableChain
public import SJSUFull.Replay.RestartStable
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
Enclose the unique solution on any checked prefix. In particular the
horizon in the plan is an upper bound on the number of blocks used.
-/

public section
noncomputable section
namespace SJSUReplay.TenGyr
open SJSUAnalysis SJSUAnalysis.PlanarModel SJSUAnalysis.Orbital
open SJSUPacked
open SJSUReplay.Giga (Plan)
open SJSUReplay.Ten (values jets)
open SJSULong (VariableChain)

theorem massTest : MassTest (l^2) c m tenGyrTolerance :=
  ⟨masses.gm,masses.exact,masses.approx,masses.close⟩

namespace Ready
variable {p : Plan} {C r ρ : ℝ} {a : Series} {n i : Nat} {rev : Bool}
variable (h : Ready p a rev n) (g : Fits p C r ρ)
variable {x₀ z : Phase}
include h

theorem data (hi : i < n) :
    ∃ b, PathTests (l^2) m tenGyrTolerance b (SJSUPacked.path (a.jet i).data) := by
  obtain ⟨_,hv,_⟩ := h.path i hi
  rw [← mass_matches]
  exact ⟨_,(interval_pass hv).2.valid masses.gm solar_matches mass_size⟩

include g

theorem check (hi : i < n) :
    Valid (jets a i) (newton (l^2) c) (24/10^47) (65/10^24) 1 6 := by
  obtain ⟨_,hp⟩ := h.data hi
  have hc : Controlled (values a i) 6 C := g.control (h.good i hi.le)
  have hf := hc.bound
  rw [(h.join hi).initial] at hf
  have reg := planarRegime masses.gravity masses.exact
  exact (hp.residuals tenGyrAdmissible massTest reg.dim).valid reg
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hc.B_nonneg hf

theorem chain (hn : n ≤ p.ticks) :
    VariableChain (newton (l^2) c) n (values a) (jets a) (fun _ => 6)
      (fun _ => C) (radius C r) (24/10^47) (65/10^24) 1 U V := by
  exact ⟨fun i hi => g.control (h.good i hi),fun _ => h.check g,fun _ => h.join,
    fun _ hi => (g.close (hi.le.trans hn)).trans (by norm_num),
    fun _ hi => g.advance (hi.trans_le hn)⟩

theorem inside (hs : ‖z-readPoint (SJSUReplay.initial rev) 160‖ ≤ 1/2^160)
    (hx : ‖x₀-z‖ ≤ ρ) : Inside (values a 0) x₀ (radius C r 0) := by
  have hc : Controlled (values a 0) 6 C := g.control (h.good 0 (Nat.zero_le _))
  apply hc.start
  have eq : (values a 0).center = readPoint (SJSUReplay.initial rev) 160 := by
    change readPoint (a.node 0).z 160 = _
    rw [h.start]
  rw [eq,radius,g.accumulation.initial]
  have hi := (norm_sub_le_norm_sub_add_norm_sub x₀ z _).trans (add_le_add hx hs)
  exact (mul_le_mul_of_nonneg_left hi g.bound).trans g.initial

theorem forward (hp : 0 < n) (hn : n ≤ p.ticks) (h₀ : Inside (values a 0) x₀ (radius C r 0)) :
    ForwardEnclosed (l^2) c x₀ (years n) n (values a) := by
  obtain ⟨x,hx,dx,un,hv,pos⟩ := (h.chain g hn).confinement h₀
  refine ⟨x,hx,dx,un,?_,fun i hi => (hv i hi).trans (g.close (hi.trans hn))⟩
  intro t ht
  obtain ⟨k,hk,s,hs,rfl⟩ := locate hp ht
  obtain ⟨_,hb⟩ := h.data hk
  apply (hb.edges.distance tenGyrAdmissible hs).apart (by decide) |>.of_near
  apply le_trans (pos k hk s hs)
  unfold ell
  linarith only [g.close (hk.le.trans hn)]

end Ready
end SJSUReplay.TenGyr
end
