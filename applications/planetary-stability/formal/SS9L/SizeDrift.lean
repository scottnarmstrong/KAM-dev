/-
Copyright (c) 2026. All rights reserved.
-/
module
public import SS9L.SizeField
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Osculating semimajor axis at every real date

The derivative of the reciprocal axis involves only the disturbing
acceleration. Taking the square root of the difference from a constant
upper bound gives a drift estimate that requires no speed bound as input.
-/
@[expose] public section
noncomputable section
namespace SS9.ExtendedAxis
open Edge Bands Set

def alpha (i : Fin 9) (x : State 3) : ℝ :=
  2 / len (x.1 i) - sqLen (x.2 i) / mu i

def semimajor (i : Fin 9) (x : State 3) : ℝ := 1 / alpha i x

def upper (i : Fin 9) : ℝ := 2 / lowerAU i.val

def root (i : Fin 9) (x : State 3) : ℝ := Real.sqrt (upper i - alpha i x)

theorem mu_pos (i : Fin 9) : 0 < mu i := lt_of_lt_of_le (by norm_num) (mu_bounds i).1

theorem lengths {x : State 3} (v : InBands x.1) (i : Fin 9) :
    0 < len (x.1 i) ∧ 0 < upper i - alpha i x ∧
    root i x ^ 2 = upper i - alpha i x ∧ len (x.2 i) ≤ (mu i * root i x) / 6 := by
  have P := mu_pos i
  have Q := sq_nonneg' (x.2 i)
  have h : 2 / len (x.1 i) < upper i :=
    div_lt_div_of_pos_left (by norm_num) (sun_pos i) (v.solar i).1
  have s : 0 < upper i - alpha i x := by
    unfold alpha
    linarith only [h,div_nonneg Q P.le]
  have eq : root i x ^ 2 = upper i - alpha i x := Real.sq_sqrt s.le
  have a : 0 < root i x := Real.sqrt_pos.mpr s
  refine ⟨(sun_pos i).trans (v.solar i).1,s,eq,?_⟩
  apply le_of_sq_le_sq _ (by positivity)
  have lhs : sqLen (x.2 i) ≤ mu i * root i x ^ 2 := by
    rw [eq,alpha,mul_sub,mul_sub,mul_div_cancel₀ _ P.ne']
    linarith only [mul_le_mul_of_nonneg_left h.le P.le]
  rw [len_sq,div_pow,mul_pow]
  apply lhs.trans
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 6^2)]
  have m := mul_le_mul_of_nonneg_right
    (le_trans (by norm_num : (6:ℝ)^2 ≤ 39) (mu_bounds i).1)
    (mul_nonneg P.le (sq_nonneg (root i x)))
  linarith only [m]

variable {q : ℝ → Vec 3} {v : Vec 3} {t : ℝ}

theorem sq_deriv (d : HasDerivAt q v t) :
    HasDerivAt (fun s ↦ sqLen (q s)) (2*dot (q t) v) t := by
  unfold dot sqLen
  rw [Finset.mul_sum]
  apply HasDerivAt.fun_sum
  intro i _
  convert (hasDerivAt_pi.mp d i).pow 2 using 1
  norm_num
  ring

theorem radius_deriv (d : HasDerivAt q v t) (h : 0 < len (q t)) :
    HasDerivAt (fun s ↦ len (q s)) (dot (q t) v / len (q t)) t := by
  have hp : sqLen (q t) ≠ 0 := by rw [← len_sq]; exact (sq_pos_of_pos h).ne'
  have dh := (sq_deriv d).sqrt hp
  rw [mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)] at dh
  exact dh

theorem dot_accel (q : Configuration 3) (i : Fin 9) (v : Vec 3) :
    dot v (acceleration q i) =
      -(mu i/len (q i)^3) * dot (q i) v - dot v (disturbing q i) := by
  rw [central_decomposition]
  change dot v (-((mu i/len (q i)^3) • q i) - disturbing q i) = _
  simp only [dot,Pi.sub_apply,Pi.neg_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,
    mul_sub,Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  ring

variable {u : ℝ → State 3}

theorem alpha_deriv (i : Fin 9) (d : HasDerivAt u ((u t).2,acceleration (u t).1) t)
    (h : 0 < len ((u t).1 i)) :
    HasDerivAt (fun s ↦ alpha i (u s))
      (2 * dot ((u t).2 i) (disturbing (u t).1 i) / mu i) t := by
  have qd : HasDerivAt (fun s ↦ (u s).1) (u t).2 t :=
    (ContinuousLinearMap.fst ℝ (Configuration 3) (Configuration 3)).hasFDerivAt.comp_hasDerivAt t d
  have vd : HasDerivAt (fun s ↦ (u s).2) (acceleration (u t).1) t :=
    (ContinuousLinearMap.snd ℝ (Configuration 3) (Configuration 3)).hasFDerivAt.comp_hasDerivAt t d
  have a := (hasDerivAt_const t (2:ℝ)).div (radius_deriv (hasDerivAt_pi.mp qd i) h) h.ne'
  have b := (sq_deriv (hasDerivAt_pi.mp vd i)).div_const (mu i)
  have P := mu_pos i
  convert a.sub b using 1
  · rfl
  · simp only [dot_accel]
    field_simp
    ring

def rate (i : Fin 9) (s : State 3) :=
  -(dot (s.2 i) (disturbing s.1 i))/(mu i * root i s)

theorem root_deriv (i : Fin 9) (d : HasDerivAt u ((u t).2,acceleration (u t).1) t)
    (h : InBands (u t).1) :
    HasDerivAt (fun s ↦ root i (u s)) (rate i (u t)) t := by
  obtain ⟨pos,s,_,_⟩ := lengths (x := u t) h i
  have hd := ((hasDerivAt_const t (upper i)).sub (alpha_deriv i d pos)).sqrt s.ne'
  convert hd using 1
  · rfl
  unfold rate root
  simp only [Pi.sub_apply]
  ring

theorem rate_of_work (i : Fin 9) {x : State 3} (h : InBands x.1) {E : ℝ} (hp : 0 ≤ E)
    (bound : |dot (x.2 i) (disturbing x.1 i)| ≤ E * len (x.2 i)) :
    |rate i x| ≤ E/6 := by
  obtain ⟨_,pos,_,v⟩ := lengths (x := x) h i
  have m := mu_pos i
  have p : 0 < root i x := Real.sqrt_pos.mpr pos
  rw [rate,abs_div,abs_neg,abs_of_pos (by positivity : 0 < mu i * root i x),
    div_le_iff₀ (by positivity : 0 < mu i * root i x)]
  exact bound.trans ((mul_le_mul_of_nonneg_left v hp).trans_eq
    (by ring))

theorem rate_bound (i : Fin 9) {x : State 3} (h : InBands x.1) :
    |rate i x| ≤ 1/240 := by
  exact (rate_of_work i h (by norm_num : (0:ℝ) ≤ 1/40) (work h i (x.2 i))).trans_eq (by norm_num)

variable {T : ℝ}

theorem root_continuous (i : Fin 9) (ode : Follows acceleration u 0 T)
    (safe : ∀ t ∈ Icc 0 T, InBands (u t).1) :
    ContinuousOn (fun s ↦ root i (u s)) (Icc 0 T) := by
  have c : ContinuousOn u (Icc 0 T) := fun t ht ↦ (ode t ht).continuousWithinAt
  have sqc (f : ℝ → Vec 3) (cf : ContinuousOn f (Icc 0 T)) :
      ContinuousOn (fun s ↦ sqLen (f s)) (Icc 0 T) := by
    apply continuousOn_finsetSum
    intro a _
    exact (continuousOn_pi.mp cf a).pow 2
  have r := (sqc _ (continuousOn_pi.mp c.fst i)).sqrt
  have v := sqc _ (continuousOn_pi.mp c.snd i)
  exact (continuousOn_const.sub ((continuousOn_const.div r
    (fun s hs ↦ (lengths (x := u s) (safe s hs) i).1.ne')).sub (v.div_const _))).sqrt

theorem drift_with (i : Fin 9) (ode : Follows acceleration u 0 T)
    (safe : ∀ t ∈ Icc 0 T, InBands (u t).1)
    {E : ℝ} (bound : ∀ t ∈ Icc 0 T, |rate i (u t)| ≤ E)
    {l r : ℝ} (l₀ : 0 ≤ l) (h : l ≤ r) (r₁ : r ≤ T) :
    |root i (u r) - root i (u l)| ≤ (r-l)*E := by
  rcases h.eq_or_lt with rfl | lt
  · simp
  have subset := Icc_subset_Icc l₀ r₁
  have D (s : ℝ) (hs : s ∈ Ioo l r) :
      HasDerivAt (fun t ↦ root i (u t)) (rate i (u s)) s := by
    have H := subset (Ioo_subset_Icc_self hs)
    exact root_deriv i ((ode s H).hasDerivAt
      (Icc_mem_nhds (l₀.trans_lt hs.1) (hs.2.trans_le r₁))) (safe s H)
  obtain ⟨s,hs,eq⟩ := exists_hasDerivAt_eq_slope (fun t ↦ root i (u t))
    (fun t ↦ rate i (u t)) lt ((root_continuous i ode safe).mono subset) D
  have b := bound s (subset (Ioo_subset_Icc_self hs))
  rw [eq,abs_div,abs_of_pos (sub_pos.mpr lt),div_le_iff₀ (sub_pos.mpr lt)] at b
  linarith only [b]

theorem drift (i : Fin 9) (ode : Follows acceleration u 0 T)
    (safe : ∀ t ∈ Icc 0 T, InBands (u t).1)
    {l r : ℝ} (l₀ : 0 ≤ l) (h : l ≤ r) (r₁ : r ≤ T) :
    |root i (u r) - root i (u l)| ≤ (r-l)/240 := by
  have H := drift_with i ode safe (fun s hs ↦ rate_bound i (x := u s) (safe s hs)) l₀ h r₁
  linarith only [H]

end SS9.ExtendedAxis
end
end
