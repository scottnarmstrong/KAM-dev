/-
Copyright (c) 2026. All rights reserved.
-/
module
public import SS9Wide.Interpolation
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A sharper single-step estimate for the nonlinear remainder

A polynomial supersolution bounds the response to a constant forcing b
and to an initial velocity mismatch d. The term from the forcing at the
right endpoint costs 25/23 times the step duration.
-/
@[expose] public section
noncomputable section
namespace SS9Wide
open SS9 Set

namespace Endpoint
def pos (d b s : ℝ) : ℝ := d*s + b/2*s^2 + (3*d/2)*s^3 + (8*b/23)*s^4
def vel (d b s : ℝ) : ℝ := d + b*s + (9*d/2)*s^2 + (32*b/23)*s^3
def acc (d b s : ℝ) : ℝ := b + (9*d)*s + (96*b/23)*s^2

theorem pos_deriv (d b s : ℝ) : HasDerivAt (pos d b) (vel d b s) s := by
  have x := hasDerivAt_id' s
  have f := (((x.const_mul d).add ((x.pow 2).const_mul (b/2))).add
    ((x.pow 3).const_mul (3*d/2))).add ((x.pow 4).const_mul (8*b/23))
  convert f using 1
  · rfl
  unfold vel
  ring

theorem vel_deriv (d b s : ℝ) : HasDerivAt (vel d b) (acc d b s) s := by
  have x := hasDerivAt_id' s
  have f := (((x.const_mul b).const_add d).add
    ((x.pow 2).const_mul (9*d/2))).add ((x.pow 3).const_mul (32*b/23))
  convert f using 1
  · rfl
  unfold acc
  ring

theorem supersolution {d b s : ℝ} (hd : 0 ≤ d) (hb : 0 ≤ b) (hs : s ∈ Icc 0 (1/4:ℝ)) :
    8 * pos d b s + b ≤ acc d b s := by
  have short := pow_le_pow_left₀ hs.1 hs.2 2
  have u := mul_nonneg hd hs.1
  have v := mul_nonneg hb (sq_nonneg s)
  unfold pos acc
  linarith only [u,mul_le_mul_of_nonneg_left short u,mul_le_mul_of_nonneg_left short v]

theorem velocity_cap {d b h : ℝ} (hd : 0 ≤ d) (hb : 0 ≤ b)
    (hh : h ∈ Icc (1/8:ℝ) (1/4)) :
    vel d b h ≤ h * (25/23*b + 10*d) := by
  have hn := (by norm_num : (0:ℝ) ≤ 1/8).trans hh.1
  have u := mul_nonneg hd hn
  have v := mul_nonneg hb hn
  unfold vel
  linarith only [u,mul_le_mul_of_nonneg_left hh.1 hd,mul_le_mul_of_nonneg_left hh.2 u,
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn hh.2 2) v]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {z v a : ℝ → E} {t h d b : ℝ}

theorem velocity (hh : h ∈ Icc (1/8:ℝ) (1/4))
    (dz : ∀ s ∈ Icc 0 h, HasDerivWithinAt z (v s) (Icc 0 h) s)
    (dv : ∀ s ∈ Icc 0 h, HasDerivWithinAt v (a s) (Icc 0 h) s)
    (l : z 0 = 0) (r : ‖v 0‖ ≤ d) (hb : 0 ≤ b)
    (bound : ∀ s ∈ Icc 0 h, ‖a s‖ ≤ 8*‖z s‖ + b) :
    ‖v h‖ ≤ h * (25/23*b + 10*d) := by
  have hd := (norm_nonneg _).trans r
  have hn := (by norm_num : (0:ℝ) ≤ 1/8).trans hh.1
  have start : (0:ℝ) ∈ Icc 0 h := ⟨le_rfl, hn⟩
  have hc : ContinuousOn (fun s ↦ ‖z s‖ - pos d b s) (Icc 0 h) :=
    (show ContinuousOn z _ from fun s hs ↦ (dz s hs).continuousWithinAt).norm.sub
      (fun s _ ↦ (pos_deriv d b s).continuousAt.continuousWithinAt)
  obtain ⟨u,hu,peak⟩ := isCompact_Icc.exists_isMaxOn ⟨0,start⟩ hc
  let M := ‖z u‖ - pos d b u
  have excess (s : ℝ) (hs : s ∈ Icc 0 h) : ‖z s‖ - pos d b s ≤ M := peak hs
  have d₂ (s : ℝ) : HasDerivAt (fun x ↦ vel d b x + (8*M)*x) (acc d b s + 8*M) s := by
    convert (vel_deriv d b s).add ((hasDerivAt_id' s).const_mul (8*M)) using 1
    ring
  have accel (s : ℝ) (hs : s ∈ Icc 0 h) : ‖a s‖ ≤ acc d b s + 8*M := by
    have comp := supersolution hd hb (show s ∈ Icc (0:ℝ) (1/4) from
      ⟨hs.1,hs.2.trans hh.2⟩)
    linarith only [comp,bound s hs,excess s hs]
  have speed (s : ℝ) (hs : s ∈ Icc 0 h) : ‖v s‖ ≤ vel d b s + (8*M)*s :=
    majorize dv (by simpa [vel] using r) d₂ accel hs
  have d₁ (s : ℝ) : HasDerivAt (fun x ↦ pos d b x + (4*M)*x^2) (vel d b s + (8*M)*s) s := by
    convert (pos_deriv d b s).add (((hasDerivAt_id' s).pow 2).const_mul (4*M)) using 1
    ring
  have coord := majorize dz (by simp [l,pos]) d₁ speed hu
  have upper : M ≤ 0 := by
    by_contra! hM
    have hshort := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu.1 (hu.2.trans hh.2) 2) hM.le
    have hx : M = ‖z u‖ - pos d b u := rfl
    linarith only [hx,coord,hshort,hM]
  exact (speed h ⟨hn,le_rfl⟩).trans
    (by linarith only [velocity_cap hd hb hh,mul_nonpos_of_nonpos_of_nonneg upper hn])

theorem bound {w : ℝ → E × E}
    (hh : h ∈ Icc (1/8:ℝ) (1/4))
    (hw : ∀ t ∈ Icc 0 h, HasDerivWithinAt w ((w t).2, a t) (Icc 0 h) t)
    (hz₀ : (w 0).1 = 0) (hv₀ : ‖(w 0).2‖ ≤ d) (hb : 0 ≤ b)
    (ha : ∀ t ∈ Icc 0 h, ‖a t‖ ≤ 8*‖(w t).1‖ + b) :
    ‖w h‖ ≤ h * (25/23*b + 10*d) := by
  have hd := (norm_nonneg _).trans hv₀
  have dz (s : ℝ) (hs : s ∈ Icc 0 h) :=
    (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivWithinAt s (hw s hs)
  have dv (s : ℝ) (hs : s ∈ Icc 0 h) :=
    (ContinuousLinearMap.snd ℝ E E).hasFDerivAt.comp_hasDerivWithinAt s (hw s hs)
  have q := second_order_le (z := fun s ↦ (w s).1) (v := fun s ↦ (w s).2)
    (a := a) (r := 0) hh dz dv (by rw [hz₀,norm_zero]) hv₀ hb ha h
    ⟨le_trans (by norm_num) hh.1,le_rfl⟩
  apply max_le _ (velocity (z := fun s ↦ (w s).1) (v := fun s ↦ (w s).2)
    (a := a) hh dz dv hz₀ hv₀ hb ha)
  linarith only [q.1,hd,hb,mul_le_mul_of_nonneg_right hh.1 hd,
    mul_le_mul_of_nonneg_right hh.1 hb]

end Endpoint
end SS9Wide
end
end
