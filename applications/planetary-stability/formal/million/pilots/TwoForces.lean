/-
Copyright (c) 2026. All rights reserved.
-/
module
public import SS9L.SizeResult
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Curvature of the squared radial difference in the two outer orbits

The bars on the nine semimajor axes and 45 distances are the ones
used by the million-year checker. A zero and a stationary point in a
single year force positive curvature over that year.
-/
@[expose] public section
noncomputable section
namespace SS9L.Two
open SS9 SS9.ExtendedAxis SS9.Edge SS9.Bands Set

def OuterIndex (i : Fin 9) : Prop := i = 7 ∨ i = 8

def dist (j : Fin 9) : ℕ := if j.val < 6 then 16000000 else 5000000

theorem outer_gap : ∀ i j : Fin 9, (i = 7 ∨ i = 8) → i ≠ j →
    dist j ≤ low (pairIndex i j) ∨ dist j + high i.val ≤ low j.val ∨
      dist j + high j.val ≤ low i.val := by decide +kernel

theorem outer_work {q : Configuration 3} (good : InBands q) {i : Fin 9} (hi : OuterIndex i)
    (v : Vec 3) : |dot v (disturbing q i)| ≤ 28/10000 * len v := by
  refine work_of_sum (D := fun j ↦ (dist j:ℝ)/10^6) good i v ?_
    (fun j ne ↦ gap_of_guard good ne (outer_gap i j hi ne)) ?_
  · intro j
    unfold dist
    split <;> norm_num
  · norm_num [Data.masses,lowerAU,low,dist,Fin.sum_univ_succ]

def radial (u : ℝ → State 3) (t : ℝ) : ℝ :=
  sqLen ((u t).1 8) - sqLen ((u t).1 7)

theorem radial_continuous {T : ℝ} {u : ℝ → State 3} (ode : Follows acceleration u 0 T) :
    ContinuousOn (radial u) (Icc 0 T) := by
  have c : ContinuousOn u (Icc 0 T) := fun t ht ↦ (ode t ht).continuousWithinAt
  have a (i : Fin 9) : ContinuousOn (fun t ↦ sqLen ((u t).1 i)) (Icc 0 T) := by
    apply continuousOn_finsetSum
    intro j _
    exact ((continuous_apply j).comp_continuousOn
      ((continuous_apply i).comp_continuousOn c.fst)).pow 2
  exact (a 8).sub (a 7)

theorem outer_mass {i : Fin 9} (hi : OuterIndex i) : |mu i - 3948/100| ≤ 1/100 := by
  rcases hi with rfl | rfl <;> norm_num [mu,muSun,Data.masses,Data.kappa]

def speed (i : Fin 9) (x : State 3) : ℝ := 2 * dot (x.1 i) (x.2 i)
def bend (i : Fin 9) (x : State 3) : ℝ :=
  2 * (sqLen (x.2 i) + dot (x.1 i) (acceleration x.1 i))
def radialSpeed (u : ℝ → State 3) (t : ℝ) : ℝ := speed 8 (u t) - speed 7 (u t)
def radialBend (u : ℝ → State 3) (t : ℝ) : ℝ := bend 8 (u t) - bend 7 (u t)

variable {u : ℝ → State 3} {t : ℝ}

theorem radial_deriv (d : HasDerivAt u ((u t).2,acceleration (u t).1) t) :
    HasDerivAt (radial u) (radialSpeed u t) t := by
  have q : HasDerivAt (fun s ↦ (u s).1) (u t).2 t :=
    (ContinuousLinearMap.fst ℝ (Configuration 3) (Configuration 3)).hasFDerivAt.comp_hasDerivAt t d
  exact (sq_deriv (hasDerivAt_pi.mp q 8)).sub (sq_deriv (hasDerivAt_pi.mp q 7))

theorem speed_deriv (i : Fin 9) (d : HasDerivAt u ((u t).2,acceleration (u t).1) t) :
    HasDerivAt (fun s ↦ speed i (u s)) (bend i (u t)) t := by
  have q : HasDerivAt (fun s ↦ (u s).1) (u t).2 t :=
    (ContinuousLinearMap.fst ℝ (Configuration 3) (Configuration 3)).hasFDerivAt.comp_hasDerivAt t d
  have p : HasDerivAt (fun s ↦ (u s).2) (acceleration (u t).1) t :=
    (ContinuousLinearMap.snd ℝ (Configuration 3) (Configuration 3)).hasFDerivAt.comp_hasDerivAt t d
  refine HasDerivAt.const_mul 2 ?_
  unfold dot sqLen
  rw [← Finset.sum_add_distrib]
  apply HasDerivAt.fun_sum
  intro j _
  rw [pow_two]
  exact (hasDerivAt_pi.mp (hasDerivAt_pi.mp q i) j).mul
    (hasDerivAt_pi.mp (hasDerivAt_pi.mp p i) j)

theorem bend_deriv (d : HasDerivAt u ((u t).2,acceleration (u t).1) t) :
    HasDerivAt (radialSpeed u) (radialBend u t) t := (speed_deriv 8 d).sub (speed_deriv 7 d)

theorem speed_continuous {T : ℝ} (ode : Follows acceleration u 0 T) :
    ContinuousOn (radialSpeed u) (Icc 0 T) := by
  have c : ContinuousOn u (Icc 0 T) := fun t ht ↦ (ode t ht).continuousWithinAt
  have a (i : Fin 9) : ContinuousOn (fun s ↦ speed i (u s)) (Icc 0 T) := by
    refine continuousOn_const.mul ?_
    apply continuousOn_finsetSum
    intro j _
    exact ((continuous_apply j).comp_continuousOn
      ((continuous_apply i).comp_continuousOn c.fst)).mul
      ((continuous_apply j).comp_continuousOn ((continuous_apply i).comp_continuousOn c.snd))
  exact (a 8).sub (a 7)

theorem bend_formula {x : State 3} (safe : InBands x.1) (i : Fin 9) :
    bend i x = 2 * (mu i * (1/len (x.1 i) - alpha i x) - dot (x.1 i) (disturbing x.1 i)) := by
  have m := mu_pos i
  have L := (sun_pos i).trans (safe.solar i).1
  have sq : dot (x.1 i) (x.1 i) = len (x.1 i)^2 := by
    rw [len_sq]
    simp only [dot,sqLen,pow_two]
  rw [bend,dot_accel,sq,alpha]
  field_simp
  ring

theorem outer_bend {x : State 3} (safe : InBands x.1) {i : Fin 9} (hi : OuterIndex i)
    (a : 0 < alpha i x) (b : alpha i x ≤ 4/100) :
    |bend i x - 2 * (3948/100 * (1/len (x.1 i) - alpha i x))| ≤
      2 * (1/1000 + 28/10000 * len (x.1 i)) := by
  have l : 27 ≤ len (x.1 i) := by
    refine le_trans ?_ (safe.solar i).1.le
    rcases hi with rfl|rfl <;> norm_num [lowerAU,low]
  have p : 0 < len (x.1 i) := by linarith only [l]
  have f : |1/len (x.1 i) - alpha i x| ≤ 1/10 := by
    have t : 1/len (x.1 i) ≤ 1/27 := one_div_le_one_div_of_le (by norm_num) l
    exact abs_le.mpr ⟨by linarith only [b,one_div_pos.mpr p],by linarith only [a,t]⟩
  have H := mul_le_mul (outer_mass hi) f (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at H
  have e := (abs_sub _ _).trans (add_le_add H (outer_work safe hi (x.1 i)))
  rw [bend_formula safe]
  rw [show ∀ x y z c : ℝ, 2*(x*y-z)-2*(c*y) = 2*((x-c)*y-z) by intros;ring,
    abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact mul_le_mul_of_nonneg_left (e.trans_eq (by ring)) (by norm_num)

variable {x : State 3}

def OuterAxes (x : State 3) : Prop :=
  (245/10000 ≤ alpha 8 x ∧ alpha 8 x ≤ 262/10000) ∧
  (322/10000 ≤ alpha 7 x ∧ alpha 7 x ≤ 343/10000)

theorem outer_axes (a : Within x) : OuterAxes x := by
  have limits (i : Fin 9) :
      97/100*standard i * alpha i x ≤ 1 ∧ 1 ≤ 103/100*standard i * alpha i x :=
    ⟨(le_div_iff₀ (a i).1).mp (a i).2.1,(div_le_iff₀ (a i).1).mp (a i).2.2⟩
  have p := limits 8
  have n := limits 7
  norm_num [standard,AxisRead.reference] at p n
  exact ⟨⟨by linarith only [p.2],by linarith only [p.1]⟩,
    ⟨by linarith only [n.2],by linarith only [n.1]⟩⟩

theorem radius_bounds (h : InBands x.1) :
    (27 < len (x.1 8) ∧ len (x.1 8) < 52) ∧
    (28 < len (x.1 7) ∧ len (x.1 7) < 32) := by
  have p := h.solar 8
  have n := h.solar 7
  norm_num [lowerAU,upperAU,low,high] at p n
  exact ⟨⟨by linarith only [p.1],by linarith only [p.2]⟩,
    ⟨by linarith only [n.1],by linarith only [n.2]⟩⟩

theorem recips {p n : ℝ} (a : 27 < p) (b : 28 < n) (c : p < 52) (d : n < 32) :
    |1/p - 1/n| ≤ 1/50 := by
  have P := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 27) a.le
  have N := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 28) b.le
  have u := one_div_le_one_div_of_le (by linarith only [a] : 0 < p) c.le
  have v := one_div_le_one_div_of_le (by linarith only [b] : 0 < n) d.le
  exact abs_le.mpr ⟨by linarith only [u,N],by linarith only [P,v]⟩

theorem close_recips {p n : ℝ} (a : 27 < p) (b : 28 < n) (u : n < 32)
    (close : |p^2 - n^2| ≤ 4) : p < 33 ∧ |1/p - 1/n| ≤ 1/10000 := by
  have l : 0 < p := by linarith only [a]
  have r : 0 < n := by linarith only [b]
  constructor
  · have H := pow_lt_pow_left₀ u r.le (by decide : (2:ℕ) ≠ 0)
    by_contra! h
    linarith only [H,(abs_le.mp close).2,pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 33) h 2]
  · have ab : 55 ≤ p+n := by linarith only [a,b]
    have Q := mul_le_mul a.le b.le (by norm_num) l.le
    have H := mul_le_mul Q ab (by norm_num) (mul_pos l r).le
    rw [show 1/p - 1/n = (n^2-p^2)/(p*n*(p+n)) by field_simp;ring,
      abs_div,abs_of_pos (by positivity : 0 < p*n*(p+n)),abs_sub_comm,
      div_le_iff₀ (by positivity : 0 < p*n*(p+n))]
    linarith only [close,H]

theorem approximations (a : OuterAxes x) (h : InBands x.1) :
    |bend 8 x - 2 * (3948/100 * (1/len (x.1 8) - alpha 8 x))| ≤
      2 * (1/1000 + 28/10000 * len (x.1 8)) ∧
    |bend 7 x - 2 * (3948/100 * (1/len (x.1 7) - alpha 7 x))| ≤
      2 * (1/1000 + 28/10000 * len (x.1 7)) := by
  obtain ⟨⟨p,q⟩,⟨n,m⟩⟩ := a
  exact ⟨outer_bend h (.inr rfl) (by linarith only [p]) (by linarith only [q]),
    outer_bend h (.inl rfl) (by linarith only [n]) (by linarith only [m])⟩

theorem global_bend (a : OuterAxes x) (h : InBands x.1) : |bend 8 x - bend 7 x| ≤ 4 := by
  have approx := approximations a h
  obtain ⟨⟨p,q⟩,⟨n,m⟩⟩ := a
  obtain ⟨⟨p₀,p₁⟩,⟨n₀,n₁⟩⟩ := radius_bounds (x := x) h
  obtain ⟨L,R⟩ := abs_le.mp (recips p₀ n₀ p₁ n₁)
  obtain ⟨s,t⟩ := abs_le.mp approx.1
  obtain ⟨u,v⟩ := abs_le.mp approx.2
  exact abs_le.mpr ⟨by linarith only [s,v,L,p₁,n₁,q,n],by linarith only [t,u,R,p₁,n₁,p,m]⟩

theorem local_bend (a : OuterAxes x) (h : InBands x.1)
    (close : |sqLen (x.1 8) - sqLen (x.1 7)| ≤ 4) :
    9/100 < bend 8 x - bend 7 x := by
  have approx := approximations a h
  obtain ⟨⟨_,q⟩,⟨n,_⟩⟩ := a
  obtain ⟨⟨p₀,_⟩,⟨n₀,n₁⟩⟩ := radius_bounds (x := x) h
  rw [← len_sq,← len_sq] at close
  obtain ⟨p₁,z⟩ := close_recips p₀ n₀ n₁ close
  have L := (abs_le.mp z).1
  have s := (abs_le.mp approx.1).1
  have v := (abs_le.mp approx.2).2
  linarith only [s,v,L,p₁,n₁,q,n]

end SS9L.Two
end
end
