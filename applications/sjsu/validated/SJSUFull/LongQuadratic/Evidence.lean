/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.LongQuadratic.Charges
public import SJSUFull.LongQuadratic.Chain
public import SJSUFull.Giga.Orbit
public import SJSUFull.Quadratic.Planar
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
Attach a second variation to the very same state and frame polynomials
used by the long first-order test. The additional hypotheses concern
only the proposed data. They include a smaller frame bound and checks
of the second differential equation on the whole quarter year.
-/

public section
noncomputable section
namespace SJSUQuadratic.Long
open SJSUAnalysis SJSUAnalysis.PlanarModel
open SJSUReplay
open SJSUReplay.Ten (values)
open Design

structure Extension where
  node : ℕ → Quad Phase
  poly : ℕ → ℝ → Quad Phase
  accel : ℕ → ℝ → Phase → Plane

namespace Extension

variable (b : Extension) (a : Series)

@[expose] def chart (i : ℕ) : Chart Plane := ⟨values a i,b.node i⟩
@[expose] def path (i : ℕ) : PolynomialData :=
  ⟨SJSUPacked.path (a.jet i).data,b.poly i,b.accel i⟩

@[expose] def data (d : Design) : Data Plane :=
  ⟨b.chart a,fun i ↦ (b.path a i).trial (l^2) c,fun _ ↦ d.B,fun _ ↦ d.C,
    fun _ ↦ d.H,d.radius,fun _ ↦ d.R⟩

/-- All join tolerances for the state and first variation come from Giga.
The map at the left endpoint is reused exactly. -/
structure Checked (d : Design) (rev : Bool) (n : ℕ) : Prop where
  ready : Giga.Ready d.plan a rev n
  frame : ∀ i, i ≤ n → ((a.node i).b : ℝ)/2^96 ≤ d.B
  bound : ∀ i, i ≤ n → Bounded (b.node i) d.H
  initial : ∀ i, i < n → b.node i = b.poly i 0
  final : ∀ i, i < n → ∀ w, ‖b.poly i (1/4) w w-b.node (i+1) w w‖ ≤ d.W*‖w‖^2
  derivative : ∀ i, i < n → ∀ t ∈ window, ∀ w,
    HasDerivWithinAt (fun s ↦ b.poly i s w w)
      ((b.poly i t w w).2,b.accel i t w) window t
  defect : ∀ i, i < n → ∀ t ∈ window, ∀ w,
    let p := b.path a i
    ‖tangent (l^2) c (p.center t).1 (b.poly i t w w).1 +
      curvature (l^2) c (p.center t).1 (p.frame t w).1 (p.frame t w).1 -
        b.accel i t w‖ ≤ d.L*‖w‖^2

namespace Checked
variable {b : Extension} {a : Series} {d : Design} {rev : Bool} {n i : ℕ}
variable (h : b.Checked a d rev n)
include h

theorem polynomial (hi : i < n) :
    (b.path a i).Test (l^2) c ε D d.L := by
  obtain ⟨_,hp⟩ := h.ready.data hi
  have reg := planarRegime masses.gravity masses.exact
  exact ⟨hp.residuals strictAdmissible Giga.strictMasses reg.dim,h.derivative i hi,
    h.defect i hi⟩

variable (g : d.Fits)
include g

theorem meeting (hi : i < n) :
    Meeting ((b.path a i).trial (l^2) c) (b.chart a i) (b.chart a (i+1))
      (Giga.U i) (Giga.V i) d.W :=
  ⟨h.ready.join hi,h.initial i hi,h.final i hi,g.join⟩

theorem control (hi : i ≤ n) : (b.chart a i).Good d.B d.C d.H := by
  have ok := h.ready.good i hi
  simp only [Giga.vertex,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨_,hp⟩,test⟩,_⟩ := ok
  let v := a.node i
  have hc : (v.p:ℝ)/2^32 ≤ d.plan.peak := by
    rw [div_le_iff₀ (by positivity)]
    exact_mod_cast hp
  have e := add_le_add_right (mul_le_mul_of_nonneg_right hc
    (by norm_num : (0:ℝ) ≤ 18/2^60)) (1/2^12 : ℝ)
  have it : InvertibleTest ((v.p:ℝ)/2^32) (1/2^12) (18/2^60) d.C := by
    refine ⟨by positivity, e.trans_lt g.inverse.valid,?_⟩
    exact (hc.trans g.inverse.bound).trans
      (mul_le_mul_of_nonneg_right (sub_le_sub_left e _) g.bound)
  have hv := ((invertible_pass test).rounded (u := v.read)).controlled it
    (by positivity) g.bound
  exact ⟨⟨g.frame,g.bound,fun w => (hv.bound w).trans
    (mul_le_mul_of_nonneg_right (h.frame i hi) (norm_nonneg w)),hv.solve⟩,h.bound i hi⟩

theorem steps (hn : n ≤ d.plan.ticks) :
    (b.data a d).Steps (newton (l^2) c) n ε D d.L Giga.U Giga.V d.W := by
  have reg := planarRegime masses.gravity masses.exact
  refine ⟨fun _ ↦ h.control g,?_,fun _ ↦ h.meeting g,
    fun _ hi ↦ g.allowance (hi.trans_le hn)⟩
  intro i hi
  exact (h.polynomial hi).good reg (by norm_num [ε]) (by norm_num [ε]) (by norm_num [D])
    g.defect (h.control g hi.le) (h.meeting g hi)

end Checked
end Extension
end SJSUQuadratic.Long
end
