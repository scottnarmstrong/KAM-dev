/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Shear.Central
public import SJSUFull.Shear.Local
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Use the inverse of each stored basis. The numerical inverse used to
certify its norm need not equal this inverse.
-/

public section
noncomputable section
namespace SJSUShear
open SJSUAnalysis SJSUBasis.Radius

variable {T d : ℕ} {ε D U V ρ : ℝ} {B C r : ℕ → ℝ}
variable {A : Configuration d → Configuration d}
variable {v : ℕ → Vertex (Configuration d)} {j : ℕ → Jet (Configuration d)}

@[expose] def trial (B C r : ℕ → ℝ) : Trial := ⟨C 0,B,fun i ↦ C (i+1),r⟩

structure Inverse (P : Projection d) (v : ℕ → Vertex (Configuration d))
    (C : ℕ → ℝ) (T : ℕ) : Prop where
  right : ∀ i ≤ 4*T, ∀ z, (v i).frame (P i z) = z
  left : ∀ i ≤ 4*T, ∀ z, P i ((v i).frame z) = z
  cap : ∀ i ≤ 4*T, ‖P i‖ ≤ C i

private theorem invert {a b : ℝ} {u : Vertex (Configuration d)} (h : Controlled u a b) :
    ∃ P : State d →L[ℝ] State d, (∀ z, u.frame (P z) = z) ∧ (∀ z, P (u.frame z) = z) ∧
      ‖P‖ ≤ b := by
  have sur : Function.Surjective u.frame.toLinearMap := by
    intro w
    obtain ⟨z,hz,_⟩ := h.solve w
    exact ⟨z,hz⟩
  let e := LinearEquiv.ofBijective u.frame.toLinearMap
    ⟨LinearMap.injective_iff_surjective.mpr sur,sur⟩
  let P := e.symm.toLinearMap.toContinuousLinearMap
  have left (z) : P (u.frame z) = z := e.symm_apply_apply z
  refine ⟨P,fun z ↦ e.apply_symm_apply z,left,?_⟩
  apply P.opNorm_le_bound h.C_nonneg
  intro z
  obtain ⟨w,hw,hb⟩ := h.solve z
  rwa [show P z = w by rw [← hw,left]]

theorem inverses (h : Chain A (4*T) v j B C r ε D 1 U V) :
    ∃ P, Inverse P v C T := by
  have each (i : ℕ) : ∃ P : State d →L[ℝ] State d, i ≤ 4*T →
      (∀ z, (v i).frame (P z) = z) ∧ (∀ z, P ((v i).frame z) = z) ∧ ‖P‖ ≤ C i := by
    by_cases hi : i ≤ 4*T
    · obtain ⟨P,hP⟩ := invert (h.control i hi)
      exact ⟨P,fun _ ↦ hP⟩
    exact ⟨0,fun hbad ↦ (hi hbad).elim⟩
  choose P hP using each
  exact ⟨P,fun i hi ↦ (hP i hi).1,fun i hi ↦ (hP i hi).2.1,fun i hi ↦ (hP i hi).2.2⟩

theorem frameOfChain (h : Chain A (4*T) v j B C r ε D 1 U V) (bnd : Caps B C T)
    {P : Projection d} (inv : Inverse P v C T) : Frame P (trial B C r) T := by
  refine ⟨inv.cap 0 (Nat.zero_le _),fun i hi ↦ ⟨(h.control i hi).B_nonneg,bnd.frame i hi⟩,
    fun i hi ↦ inv.cap _ hi,fun i hi ↦ (inv.cap _ hi).trans (bnd.inverse i hi),?_⟩
  intro i hi z
  have hb := (h.control i hi).bound (P i z)
  rwa [inv.right i hi] at hb

private theorem oneStep {b c a : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (he : 0 ≤ ε)
    (hd : 0 ≤ D) (hu : 0 ≤ U) (hv : 0 ≤ V) (hr : 0 ≤ a) :
    (64/135)*b^2*c*a^2 ≤ delta b c ε D 1 U V a := by
  have hm : 4*(b*a)/3 ≤ ell b ε a := by unfold ell; linarith
  have hs := pow_le_pow_left₀ (by positivity) hm 2
  have hg : (64/135)*b^2*a^2 ≤ 4*forcing b ε D 1 a/15 + U + V*a := by
    unfold forcing
    linarith [mul_nonneg hd hr,mul_nonneg hv hr]
  unfold delta
  linarith only [mul_le_mul_of_nonneg_left hg hc]

theorem recurrence (h : Chain A (4*T) v j B C r ε D 1 U V) (hu : 0 ≤ U)
    (hp : 0 ≤ ρ) (hr : ρ * C 0 ≤ r 0) : Recurrence (trial B C r) T ρ := by
  have aux (i : ℕ) (hi : i < 4*T) (hn : 0 ≤ r i) :
      r i + (64/135)*(B i)^2*C (i+1)*r i^2 ≤ r (i+1) :=
    (add_le_add_right (oneStep (h.control _ hi.le).B_nonneg (h.control _ hi).C_nonneg
      (h.check _ hi).ε_nonneg (h.check _ hi).D_nonneg hu (h.join _ hi).V_nonneg hn) _).trans
      (h.scalar i hi)
  have nonneg (i : ℕ) (hi : i ≤ 4*T) : 0 ≤ r i := by
    induction i with
    | zero => exact (mul_nonneg hp (h.control 0 hi).C_nonneg).trans hr
    | succ i ih =>
      have h0 := ih (by omega)
      have := (h.control _ hi).C_nonneg
      exact le_trans (by positivity) (aux i hi h0)
  exact ⟨hr,fun i hi ↦ (h.small i hi).trans (by norm_num),
    fun i hi ↦ aux i hi (nonneg i hi.le)⟩

end SJSUShear
end
