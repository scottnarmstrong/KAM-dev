/-
Copyright (c) 2026. All rights reserved.
-/
module
public import TwoForces
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Two transverse crossings hidden between annual observations

Two distinct zeroes give a stationary point. The curvature bounds
then force the derivative to be strictly increasing on the whole
open year. Rolle's theorem excludes every further zero, including
one at a boundary.
-/
@[expose] public section
noncomputable section
namespace SS9L.Two
open SS9 SS9.Bands SS9.ExtendedAxis Set

structure Bend (f v w : ℝ → ℝ) (a b : ℝ) : Prop where
  year : b = a + 1
  cf : ContinuousOn f (Icc a b)
  cv : ContinuousOn v (Icc a b)
  df : ∀ t ∈ Ioo a b, HasDerivAt f (v t) t
  dv : ∀ t ∈ Ioo a b, HasDerivAt v (w t) t
  globalBound : ∀ t ∈ Ioo a b, |w t| ≤ 4
  localBound : ∀ t ∈ Ioo a b, |f t| ≤ 4 → 0 < w t

namespace Bend
variable {f v w : ℝ → ℝ} {a b t : ℝ}

/-- Mean value theorem in product form. -/
theorem slope (cf : ContinuousOn f (Icc a b))
    (df : ∀ t ∈ Ioo a b, HasDerivAt f (v t) t)
    {l r : ℝ} (hl : a ≤ l) (lt : l < r) (hr : r ≤ b) :
    ∃ c ∈ Ioo l r, f r - f l = v c * (r-l) := by
  obtain ⟨c,hc,e⟩ := exists_hasDerivAt_eq_slope f v lt (cf.mono (Icc_subset_Icc hl hr))
    (fun s hs ↦ df s (Ioo_subset_Ioo hl hr hs))
  exact ⟨c,hc,(eq_div_iff (sub_pos.mpr lt).ne').mp e |>.symm⟩

theorem osc (year : b = a+1) (cf : ContinuousOn f (Icc a b))
    (df : ∀ t ∈ Ioo a b, HasDerivAt f (v t) t)
    (bound : ∀ s ∈ Ioo a b, |v s| ≤ 4) {l r : ℝ}
    (hl : l ∈ Icc a b) (hr : r ∈ Icc a b) : |f r - f l| ≤ 4 := by
  have aux {x y : ℝ} (hx : a ≤ x) (h : x < y) (hy : y ≤ b) : |f y - f x| ≤ 4 := by
    obtain ⟨s,hs,eq⟩ := slope cf df hx h hy
    rw [eq,abs_mul,abs_of_pos (sub_pos.mpr h)]
    have p : |v s| ≤ 4 := bound s (Ioo_subset_Ioo hx hy hs)
    exact (mul_le_mul_of_nonneg_right p (sub_pos.mpr h).le).trans (by linarith only [hx,hy,year])
  rcases lt_trichotomy l r with lt|eq|gt
  · exact aux hl.1 lt hr.2
  · simp [eq]
  · rw [abs_sub_comm]
    exact aux hr.1 gt hl.2

variable (c : Bend f v w a b)
include c

theorem localize (ht : t ∈ Ioo a b) (zero : f t = 0)
    (stat : ∃ s ∈ Ioo a b, v s = 0) :
    ∀ x ∈ Ioo a b, 0 < w x := by
  obtain ⟨s,hs,stop⟩ := stat
  have vel (x : ℝ) (hx : x ∈ Ioo a b) : |v x| ≤ 4 := by
    simpa only [stop,sub_zero] using osc c.year c.cv c.dv c.globalBound
      (Ioo_subset_Icc_self hs) (Ioo_subset_Icc_self hx)
  intro x hx
  apply c.localBound x hx
  simpa only [zero,sub_zero] using osc c.year c.cf c.df vel
    (Ioo_subset_Icc_self ht) (Ioo_subset_Icc_self hx)

theorem speed_increases (d : ∀ x ∈ Ioo a b, 0 < w x) :
    StrictMonoOn v (Ioo a b) := by
  intro l hl r hr h
  obtain ⟨s,hs,eq⟩ := slope c.cv c.dv hl.1.le h hr.2.le
  exact sub_pos.mp (eq.symm ▸ mul_pos (d s (Ioo_subset_Ioo hl.1.le hr.2.le hs)) (sub_pos.mpr h))

theorem between {l r : ℝ} (hl : a ≤ l) (h : l < r) (hr : r ≤ b)
    (fl : f l = 0) (fr : f r = 0) : ∃ t ∈ Ioo l r, v t = 0 := by
  obtain ⟨t,ht,e⟩ := slope c.cf c.df hl h hr
  rw [fr,fl,sub_self] at e
  exact ⟨t,ht,(mul_eq_zero.mp e.symm).resolve_right (sub_pos.mpr h).ne'⟩

theorem no_three (inc : StrictMonoOn v (Ioo a b)) {x y z : ℝ} (l : a ≤ x) (q : x < y)
    (r : y < z) (u : z ≤ b) (fx : f x = 0) (fy : f y = 0) (fz : f z = 0) :
    False := by
  obtain ⟨d,hd,D⟩ := c.between l q (r.le.trans u) fx fy
  obtain ⟨e,he,E⟩ := c.between (l.trans q.le) r u fy fz
  have H := inc (Ioo_subset_Ioo l (r.le.trans u) hd) (Ioo_subset_Ioo (l.trans q.le) u he)
    (hd.2.trans he.1)
  exact (ne_of_lt H) (D.trans E.symm)

theorem precise {x y : ℝ} (hx : x ∈ Ioo a b) (hy : y ∈ Ioo a b) (lt : x < y)
    (fx : f x = 0) (fy : f y = 0) :
    v x < 0 ∧ 0 < v y ∧
    (∀ z ∈ Icc a b, f z = 0 ↔ z = x ∨ z = y) ∧
    0 < f a ∧ 0 < f b := by
  obtain ⟨p,hp,z⟩ := c.between hx.1.le lt hy.2.le fx fy
  have sub := Ioo_subset_Ioo hx.1.le hy.2.le hp
  have inc := c.speed_increases (c.localize hx fx ⟨p,sub,z⟩)
  have fwd := inc hx sub hp.1
  have rev := inc sub hy hp.2
  rw [z] at fwd rev
  refine ⟨fwd,rev,?_,?_,?_⟩
  · intro j hj
    constructor
    · intro fj
      rcases lt_trichotomy j x with before | eq | after
      · exact (c.no_three inc hj.1 before lt hy.2.le fj fx fy).elim
      · exact Or.inl eq
      rcases lt_trichotomy j y with pre | eq | post
      · exact (c.no_three inc hx.1.le after pre hy.2.le fx fj fy).elim
      · exact Or.inr eq
      · exact (c.no_three inc hx.1.le lt post hj.2 fx fy fj).elim
    · rintro (rfl | rfl) <;> assumption
  · obtain ⟨j,hj,H⟩ := slope c.cf c.df le_rfl hx.1 hx.2.le
    have d := inc (Ioo_subset_Ioo le_rfl hx.2.le hj) hx hj.2
    have e := mul_neg_of_neg_of_pos (d.trans fwd) (sub_pos.mpr hx.1)
    linarith only [e,H,fx]
  · obtain ⟨j,hj,H⟩ := slope c.cf c.df hy.1.le hy.2 le_rfl
    have d := inc hy (Ioo_subset_Ioo hy.1.le le_rfl hj) hj.1
    have e := mul_pos (rev.trans d) (sub_pos.mpr hy.2)
    linarith only [e,H,fy]

end Bend

/-- Both endpoint values are positive. Each change of order has
a separate bracket of width 1/128 Julian year. -/
def DoubleChange (u : ℝ → State 3) (a : ℝ) : Prop :=
  0 < radial u a ∧ 0 < radial u (a+1) ∧
    ∃ x ∈ Ioo (a+49/128) (a+50/128), ∃ y ∈ Ioo (a+127/128) (a+1),
      radial u x = 0 ∧ radial u y = 0 ∧
      HasDerivAt (radial u) (radialSpeed u x) x ∧
      HasDerivAt (radial u) (radialSpeed u y) y ∧
      radialSpeed u x < 0 ∧ 0 < radialSpeed u y ∧
      ∀ z ∈ Icc a (a+1), radial u z = 0 ↔ z = x ∨ z = y

theorem curvature {u : ℝ → State 3} {a : ℝ} (ha : 0 ≤ a)
    (ode : Follows acceleration u 0 (a+1))
    (safe : ∀ t ∈ Icc 0 (a+1), InBands (u t).1)
    (axes : ∀ t ∈ Icc 0 (a+1), Within (u t)) :
    Bend (radial u) (radialSpeed u) (radialBend u) a (a+1) := by
  have sub := Icc_subset_Icc ha (le_rfl : a+1 ≤ a+1)
  have when (t : ℝ) (ht : t ∈ Ioo a (a+1)) := sub (Ioo_subset_Icc_self ht)
  have D (t : ℝ) (ht : t ∈ Ioo a (a+1)) :=
    (ode t (when t ht)).hasDerivAt (Icc_mem_nhds (ha.trans_lt ht.1) ht.2)
  exact ⟨rfl,(radial_continuous ode).mono sub,(speed_continuous ode).mono sub,
    fun t ht ↦ radial_deriv (D t ht),fun t ht ↦ bend_deriv (D t ht),
    fun t ht ↦ global_bend (outer_axes (axes t (when t ht))) (safe t (when t ht)),
    fun t ht z ↦ lt_trans (by norm_num) (local_bend (outer_axes (axes t (when t ht)))
      (safe t (when t ht)) z)⟩

theorem twice {u : ℝ → State 3} {a : ℝ}
    (c : Bend (radial u) (radialSpeed u) (radialBend u) a (a+1))
    (p : 0 < radial u (a+49/128)) (q : radial u (a+50/128) < 0)
    (r : radial u (a+127/128) < 0) (s : 0 < radial u (a+1)) :
    DoubleChange u a := by
  obtain ⟨x,hx,ex⟩ := intermediate_value_Ioo' (by linarith : a+49/128 ≤ a+50/128)
    (c.cf.mono (Icc_subset_Icc (by linarith) (by linarith)))
    (show (0:ℝ) ∈ Ioo (radial u (a+50/128)) (radial u (a+49/128)) from ⟨q,p⟩)
  obtain ⟨y,hy,ey⟩ := intermediate_value_Ioo (by linarith : a+127/128 ≤ a+1)
    (c.cf.mono (Icc_subset_Icc (by linarith) le_rfl))
    (show (0:ℝ) ∈ Ioo (radial u (a+127/128)) (radial u (a+1)) from ⟨r,s⟩)
  have X : x ∈ Ioo a (a+1) := Ioo_subset_Ioo (by linarith) (by linarith) hx
  have Y : y ∈ Ioo a (a+1) := Ioo_subset_Ioo (by linarith) le_rfl hy
  obtain ⟨d,e,unique,left,right⟩ := c.precise X Y (by linarith only [hx.2,hy.1]) ex ey
  exact ⟨left,right,x,hx,y,hy,ex,ey,c.df x X,c.df y Y,d,e,unique⟩

end SS9L.Two
end
end
