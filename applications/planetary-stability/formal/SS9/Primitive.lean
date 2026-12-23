/-
Copyright (c) 2026. All rights reserved.
-/
module
public import SS9.Transport
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel

/-!
# Velocity estimates using bounded primitives

The absolute integrals of the componentwise residuals over a closed step
bound primitives starting at zero. There is no need to estimate the integral
of the pointwise maximum of all components. This gives another way to
bound the growth in moving coordinates.
-/

@[expose] public section
noncomputable section
namespace SS9
open Set
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {z v a f : ℝ → E} {h b e d : ℝ}

/-- The primitive of a forcing term starts at zero and is small throughout. -/
def PrimitiveBound (f : ℝ → E) (h e : ℝ) : Prop :=
  ∃ g : ℝ → E, g 0 = 0 ∧ (∀ t ∈ Icc 0 h, HasDerivWithinAt g (f t) (Icc 0 h) t) ∧
    ∀ t ∈ Icc 0 h, ‖g t‖ ≤ h * e

private theorem from_velocity_max {M : ℝ}
    (hz : ∀ t ∈ Icc 0 h, HasDerivWithinAt z (v t) (Icc 0 h) t)
    (hz₀ : z 0 = 0) (hm : ∀ t ∈ Icc 0 h, ‖v t‖ ≤ M)
    {t : ℝ} (ht : t ∈ Icc 0 h) : ‖z t‖ ≤ M*t := by
  have q := norm_image_sub_le_of_norm_deriv_le_segment' hz
    (fun s hs ↦ hm s (Ico_subset_Icc_self hs)) t ht
  simpa only [hz₀, sub_zero] using q

private theorem quadratic_velocity {M : ℝ}
    (hv : ∀ t ∈ Icc 0 h, HasDerivWithinAt v (a t) (Icc 0 h) t)
    (hv₀ : ‖v 0‖ ≤ d) (ha : ∀ t ∈ Icc 0 h, ‖a t‖ ≤ 8*(M*t) + b)
    {t : ℝ} (ht : t ∈ Icc 0 h) : ‖v t‖ ≤ d + b*t + 4*M*t^2 := by
  let B (s : ℝ) := d + b*s + 4*M*s^2
  have hB (s : ℝ) : HasDerivAt B (8*(M*s)+b) s := by
    have dd := ((hasDerivAt_const s d).add ((hasDerivAt_id' s).const_mul b)).add
      (((hasDerivAt_id' s).pow 2).const_mul (4*M))
    convert dd using 1
    ring
  exact image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (f := v) (f' := a) (B := B) (B' := fun s ↦ 8*(M*s)+b)
    (fun x hx ↦ (hv _ hx).continuousWithinAt)
    (fun x hx ↦ (hv _ (Ico_subset_Icc_self hx)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem hx))
    (by simpa [B] using hv₀) hB (fun _ hx ↦ ha _ (Ico_subset_Icc_self hx)) ht

/-- A second order endpoint estimate with a primitive bound on the residual. -/
theorem endpoint_of_primitive {w : ℝ → E × E}
    (hh : h ∈ Icc (1/8 : ℝ) (1/4))
    (hw : ∀ t ∈ Icc 0 h, HasDerivWithinAt w ((w t).2, a t) (Icc 0 h) t)
    (hz₀ : (w 0).1 = 0) (hv₀ : ‖(w 0).2‖ ≤ d) (hb : 0 ≤ b)
    (prim : PrimitiveBound f h e)
    (ha : ∀ t ∈ Icc 0 h, ‖a t - f t‖ ≤ 8*‖(w t).1‖ + b) :
    ‖w h‖ ≤ h * ((e+b+8*d)/(3/4)) := by
  let v (t : ℝ) := (w t).2
  let z (t : ℝ) := (w t).1
  have hd := (norm_nonneg _).trans hv₀
  have hz (t : ℝ) (ht : t ∈ Icc 0 h) : HasDerivWithinAt z (v t) (Icc 0 h) t :=
    (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivWithinAt t (hw t ht)
  have hv (t : ℝ) (ht : t ∈ Icc 0 h) : HasDerivWithinAt v (a t) (Icc 0 h) t :=
    (ContinuousLinearMap.snd ℝ E E).hasFDerivAt.comp_hasDerivWithinAt t (hw t ht)
  have hpos : 0 ≤ h := le_trans (by norm_num) hh.1
  have hc : ContinuousOn v (Icc 0 h) := fun t ht ↦ (hv t ht).continuousWithinAt
  obtain ⟨s,hs,hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0,left_mem_Icc.mpr hpos⟩ hc.norm
  let M := ‖v s‖
  have mp : 0 ≤ M := norm_nonneg _
  have small (t : ℝ) (ht : t ∈ Icc 0 h) : ‖z t‖ ≤ M*t :=
    from_velocity_max hz hz₀ (fun _ hr ↦ hmax hr) ht
  obtain ⟨g,g₀,dg,mg⟩ := prim
  have q := quadratic_velocity (v := fun t ↦ v t - g t) (a := fun t ↦ a t - f t)
    (d := d) (b := b) (M := M) (fun t ht ↦ (hv t ht).sub (dg t ht))
    (by simpa only [g₀, sub_zero] using hv₀)
    (fun t ht ↦ (ha t ht).trans (add_le_add_left
      (mul_le_mul_of_nonneg_left (small t ht) (by norm_num : (0:ℝ) ≤ 8)) b)) hs
  have u := mul_le_mul_of_nonneg_left hs.2 hb
  have t := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.1 (hs.2.trans hh.2) 2) mp
  have mn : M ≤ h * ((e+b+8*d)/(3/4)) := by
    have le : M ≤ d + b*s + 4*M*s^2 + h*e :=
      (norm_le_norm_sub_add (v s) (g s)).trans (add_le_add q (mg s hs))
    linarith only [le, u, t, mul_le_mul_of_nonneg_right hh.1 hd]
  have endt : h ∈ Icc 0 h := right_mem_Icc.mpr hpos
  exact max_le ((small h endt).trans
    ((mul_le_of_le_one_right mp (hh.2.trans (by norm_num))).trans mn))
    (le_trans (show ‖v h‖ ≤ M from hmax endt) mn)

/-- Mean bounds for the state and variation residuals on a proposed arc. -/
structure Arc.Mean (j : Arc E) (A : E → E) (J : E → E → E) (h ε D : ℝ) : Prop where
  eps : 0 ≤ ε
  linear : 0 ≤ D
  nominal : PrimitiveBound (fun t ↦ A (j.state t).1 - j.accel t) h ε
  tangent : ∀ w, PrimitiveBound
    (fun t ↦ J (j.state t).1 (j.basis t w).1 - j.second t w) h (D * ‖w‖)

/-- The rate uses pointwise data in the position estimate and integrated
data in the endpoint estimate. -/
def Budget.meanRate (p : Budget) (ε D : ℝ) : ℝ :=
  p.C * ((ε + D * p.R + 80 * p.reach^2 + 8*p.joinError)/(3/4))

namespace Arc.Checked
variable {A : E → E} {J : E → E → E} {j : Arc E} {α β : Vertex E} {p : Budget}
variable {x₀ : E × E} {x : ℝ → E × E} {ε D : ℝ}
variable (c : j.Checked A J α β p h)
include c

theorem increment_mean (hp : p.Admissible) (reg : j.Regular A J h)
    (mean : j.Mean A J h ε D) (h₀ : ‖α.coeff x₀‖ ≤ p.R)
    (hx : Solves (field A) x₀ h x) :
    ‖β.coeff (x h) - α.coeff x₀‖ ≤ h * p.meanRate ε D := by
  let w := α.coeff x₀
  let z := fun s ↦ x s - j.state s - j.basis s w
  let f := fun s ↦ A (x s).1 - j.accel s - j.second s w
  let g := fun s ↦ (A (j.state s).1 - j.accel s) +
    (J (j.state s).1 (j.basis s w).1 - j.second s w)
  have der (s : ℝ) (hs : s ∈ Icc 0 h) :
      HasDerivWithinAt z ((z s).2, f s) (Icc 0 h) s :=
    ((hx.2 s hs).sub (c.state_deriv s hs)).sub (c.basis_deriv s hs w)
  have eq : α.frame w = x₀ - α.center := α.reconstruct x₀
  have pos : (z 0).1 = 0 := by
    dsimp only [z, Prod.fst_sub]
    rw [hx.1, c.position, c.basis_position, eq, Prod.fst_sub, sub_self]
  have vel : ‖(z 0).2‖ ≤ p.joinError := by
    have split : (z 0).2 =
        (α.center.2 - (j.state 0).2) + ((α.frame w).2 - (j.basis 0 w).2) := by
      dsimp only [z, Prod.snd_sub]
      rw [hx.1, eq, Prod.snd_sub]
      abel
    rw [split]
    exact (norm_add_le _ _).trans (add_le_add c.velocity ((c.basis_velocity w).trans
      (mul_le_mul_of_nonneg_left h₀ (mul_nonneg (by norm_num) Budget.matrix_nonneg))))
  have prim : PrimitiveBound g h (ε + D * p.R) := by
    obtain ⟨a, a₀, ha, ma⟩ := mean.nominal
    obtain ⟨b, b₀, hb, mb⟩ := mean.tangent w
    refine ⟨fun s ↦ a s + b s, by simp only [a₀,b₀,add_zero],
      fun s hs ↦ (ha s hs).add (hb s hs), ?_⟩
    intro s hs
    rw [mul_add]
    have hm : 0 ≤ h := le_trans (by norm_num) c.duration.1
    exact (norm_add_le _ _).trans (add_le_add (ma s hs) ((mb s hs).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₀ mean.linear) hm)))
  have rem (s : ℝ) (hs : s ∈ Icc 0 h) :
      ‖f s - g s‖ ≤ 8*‖(z s).1‖ + 80 * p.reach^2 := by
    let u := (x s).1 - (j.state s).1
    let v := (j.state s).1
    let y := (j.basis s w).1
    have e₁ := reg.linear s hs u y
    have e₂ := (reg.expansion s hs u (c.position_error_le hp reg h₀ hx hs)).trans
      (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg u) (c.reach_le hp reg h₀ hx hs) 2)
        (by norm_num : (0:ℝ) ≤ 80))
    have same : f s - g s =
        (J v u - J v y) + (A (v+u) - A v - J v u) := by
      rw [show v + u = (x s).1 from add_sub_cancel _ _]
      dsimp only [f,g,v,y]
      abel
    rw [same]
    exact (norm_add_le _ _).trans (add_le_add e₁ e₂)
  have bound := endpoint_of_primitive c.duration der pos vel
    (mul_nonneg (by norm_num) (sq_nonneg _)) prim rem
  dsimp only [z] at bound
  rw [c.endpoint, c.terminal] at bound
  have q := (c.right.backward _).trans (mul_le_mul_of_nonneg_left bound hp.c)
  rw [map_sub, LinearEquiv.symm_apply_apply] at q
  exact q.trans (le_of_eq (by unfold Budget.meanRate; ring))

theorem advance_mean (hp : p.Admissible) (reg : j.Regular A J h)
    (mean : j.Mean A J h ε D) (h₀ : ‖α.coeff x₀‖ ≤ p.R)
    (hx : Solves (field A) x₀ h x) :
    ‖β.coeff (x h)‖ ≤ ‖α.coeff x₀‖ + h * p.meanRate ε D := by
  rw [add_comm]
  exact (norm_le_norm_sub_add _ _).trans
    (add_le_add_left (c.increment_mean hp reg mean h₀ hx) _)

end Arc.Checked
end SS9
end
end
