/-
Copyright (c) 2026. All rights reserved.
-/
module
public import SS9Wide.Unique
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Newtonian similarity in fixed physical units

Multiplying all lengths by s² and all velocities by 1/s slows the clock by
s³. The masses stay fixed. The conditions below leave room for a common
epoch shift and keep every comparison against the original reference table.
-/
@[expose] public section
noncomputable section
namespace SS9Wide
open SS9 SS9.Data SS9.Edge SS9.Bands SS9.Barycentric SS9.ExtendedAxis Set

def dilate (s : ℝ) (x : State 3) : State 3 := (s^2 • x.1, s⁻¹ • x.2)
def clock (s τ t : ℝ) := τ + (s⁻¹)^3*t
def scaleCap : ℝ := 1 + 58/10^13

structure Allowed (s τ T : ℝ) : Prop where
  lower : 1 ≤ s
  upper : s^2 ≤ scaleCap
  start : 0 ≤ τ
  finish : clock s τ T ≤ T

variable {s τ T : ℝ}

theorem Allowed.pos (h : Allowed s τ T) : 0 < s := lt_of_lt_of_le zero_lt_one h.lower

theorem Allowed.time (h : Allowed s τ T) :
    MapsTo (clock s τ) (Icc 0 T) (Icc 0 T) := by
  intro u hu
  have hc := pow_nonneg (inv_nonneg.mpr h.pos.le) 3
  exact ⟨add_nonneg h.start (mul_nonneg hc hu.1),
    (add_le_add_right (mul_le_mul_of_nonneg_left hu.2 hc) τ).trans h.finish⟩

theorem sq_scale (s : ℝ) (q : Vec 3) : sqLen (s • q) = s^2 * sqLen q := by
  simp only [sqLen,Pi.smul_apply,smul_eq_mul,mul_pow,Finset.mul_sum]

theorem len_scale (hs : 0 ≤ s) (q : Vec 3) : len (s • q) = s * len q := by
  rw [len,sq_scale,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hs]
  rfl

theorem grav_scale (hs : 0 < s) (κ : ℝ) (q : Vec 3) :
    gravity κ (s^2 • q) = (s⁻¹)^4 • gravity κ q := by
  change (κ / len (s^2 • q) ^ 3) • s^2 • q = (s⁻¹)^4 • (κ / len q ^ 3) • q
  rw [len_scale (sq_nonneg s),smul_smul,smul_smul,mul_pow,div_eq_mul_inv,
    mul_inv_rev,div_eq_mul_inv]
  congr 1
  field_simp

theorem accel_scale (hs : 0 < s) (q : Configuration 3) :
    acceleration (s^2 • q) = (s⁻¹)^4 • acceleration q := by
  funext i
  simp only [acceleration,newton,Pi.smul_apply,← smul_sub (s^2),grav_scale hs,
    smul_sub ((s⁻¹)^4),smul_neg,Finset.smul_sum,smul_comm ((s⁻¹)^4)]

theorem similar_flow {x : ℝ → State 3} (h : Allowed s τ T)
    (dx : Follows acceleration x 0 T) :
    Follows acceleration (fun t ↦ dilate s (x (clock s τ t))) 0 T := by
  intro t ht
  have dc : HasDerivWithinAt (clock s τ) ((s⁻¹)^3) (Icc 0 T) t := by
    unfold clock
    simpa only [mul_one] using!
      (((hasDerivAt_id' t).const_mul ((s⁻¹)^3)).const_add τ).hasDerivWithinAt (s := Icc 0 T)
  have f := (dx _ (h.time ht)).scomp t dc h.time
  have q := ((ContinuousLinearMap.fst ℝ (Configuration 3)
      (Configuration 3)).hasFDerivAt.comp_hasDerivWithinAt
    t f).const_smul (s^2)
  have v := ((ContinuousLinearMap.snd ℝ (Configuration 3)
      (Configuration 3)).hasFDerivAt.comp_hasDerivWithinAt
    t f).const_smul (s⁻¹)
  have a : HasDerivWithinAt (fun t ↦ dilate s (x (clock s τ t)))
      (s^2 • (s⁻¹)^3 • (x (clock s τ t)).2,
       s⁻¹ • (s⁻¹)^3 • acceleration (x (clock s τ t)).1) (Icc 0 T) t := q.prodMk v
  have hs := h.pos
  rw [smul_smul,smul_smul,show s^2 * (s⁻¹)^3 = s⁻¹ by field_simp,
    show s⁻¹ * (s⁻¹)^3 = (s⁻¹)^4 by ring,← accel_scale hs] at a
  exact a

theorem alpha_scale (s : ℝ) (i : Fin 9) (x : State 3) :
    alpha i (dilate s x) = alpha i x / s^2 := by
  simp only [alpha,dilate,Pi.smul_apply,len_scale (sq_nonneg s),sq_scale]
  rw [inv_pow]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

def Room (q : Configuration 3) := ∀ l ∈ Icc 1 scaleCap, InBands (l • q)
def AxisRoom (x : State 3) :=
  ∀ i, 972/1000 ≤ alpha i x * standard i ∧ alpha i x * standard i ≤ 1028/1000

theorem axes_scale {x : State 3} (h : Allowed s τ T) (room : AxisRoom x) :
    Within (dilate s x) := by
  intro i
  have hs := h.pos
  have pos := (table i).1
  have cap := h.upper
  unfold scaleCap at cap
  have low : 1 ≤ s^2 := one_le_pow₀ h.lower
  have z : 0 < alpha i x :=
    pos_of_mul_pos_left (lt_of_lt_of_le (by norm_num) (room i).1) pos.le
  rw [semimajor,alpha_scale]
  have p := div_pos z (sq_pos_of_pos hs)
  rw [le_div_iff₀ p,div_le_iff₀ p,mul_div_assoc',mul_div_assoc',
    div_le_iff₀ (sq_pos_of_pos hs),le_div_iff₀ (sq_pos_of_pos hs)]
  exact ⟨p,by linarith only [(room i).2,low],by linarith only [(room i).1,cap]⟩

theorem separated_scale {q : Configuration 3} (h : Allowed s τ T)
    (sep : Separated q) : Separated (s^2 • q) := by
  have hs : 1 ≤ s^2 := one_le_pow₀ h.lower
  have grow (v : Vec 3) : len v ≤ len (s^2 • v) := by
    rw [len_scale (sq_nonneg s)]
    exact le_mul_of_one_le_left (len_nonneg _) hs
  constructor
  · intro i
    exact (sep.1 i).trans (grow _)
  · intro i k ne
    rw [Pi.smul_apply,Pi.smul_apply,← smul_sub]
    exact (sep.2 i k ne).trans (grow _)

structure Orbit (x : ℝ → State 3) (T : ℝ) : Prop where
  ode : Follows acceleration x 0 T
  sep : ∀ t ∈ Icc 0 T, Separated (x t).1
  room : ∀ t ∈ Icc 0 T, Room (x t).1
  axes : ∀ t ∈ Icc 0 T, AxisRoom (x t)

theorem Orbit.similar {x : ℝ → State 3} (u : Orbit x T) (h : Allowed s τ T) :
    SS9L.Size.Detailed (dilate s (x τ)) T := by
  have out := detailed_of_relative (similar_flow h u.ode)
    (fun _ ht ↦ separated_scale h (u.sep _ (h.time ht)))
    (fun _ ht ↦ u.room _ (h.time ht) (s^2) ⟨one_le_pow₀ h.lower,h.upper⟩)
    (fun _ ht ↦ axes_scale h (u.axes _ (h.time ht)))
  simpa only [clock,mul_zero,add_zero] using out

end SS9Wide
end
end
