/-
Copyright (c) 2026. All rights reserved.
-/
module
public import TwoChanges
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Resolving a possible minimum between two dates

Suppose that the squared radii coincide and the difference is
stationary somewhere in the same year. The local curvature bounds
then hold throughout the year. At a stationary point the tangent
parabolas of curvature 3/2 give a sharper bound on possible crossings
than the tangent lines alone.
-/
@[expose] public section
noncomputable section
namespace SS9L.Two
open SS9 SS9.Edge SS9.Bands SS9.ExtendedAxis Set

theorem upper_bend {x : State 3} (a : OuterAxes x) (h : InBands x.1)
    (close : |sqLen (x.1 8) - sqLen (x.1 7)| ≤ 4) :
    bend 8 x - bend 7 x ≤ 3/2 := by
  have approx := approximations a h
  obtain ⟨⟨p,_⟩,⟨_,m⟩⟩ := a
  obtain ⟨⟨p₀,_⟩,⟨n₀,n₁⟩⟩ := radius_bounds (x := x) h
  rw [← len_sq,← len_sq] at close
  obtain ⟨p₁,z⟩ := close_recips p₀ n₀ n₁ close
  linarith only [(abs_le.mp approx.1).2,(abs_le.mp approx.2).1,
    (abs_le.mp z).2,p₁,n₁,p,m]

namespace Bend
variable {f v w : ℝ → ℝ} {a b t : ℝ}

/-- The additional estimate on the positive curvature. -/
def Upper (f w : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∀ x ∈ Ioo a b, |f x| ≤ 4 → w x ≤ 3/2

variable (c : Bend f v w a b)
include c

theorem localized (p : Upper f w a b) {z : ℝ} (hz : z ∈ Ioo a b) (zero : f z = 0)
    (ht : t ∈ Ioo a b) (stat : v t = 0) :
    ∀ x ∈ Ioo a b, 0 < w x ∧ w x ≤ 3/2 := by
  have vel (x : ℝ) (hx : x ∈ Ioo a b) : |v x| ≤ 4 := by
    simpa only [stat,sub_zero] using osc c.year c.cv c.dv c.globalBound
      (Ioo_subset_Icc_self ht) (Ioo_subset_Icc_self hx)
  intro x hx
  have close : |f x| ≤ 4 := by
    simpa only [zero,sub_zero] using osc c.year c.cf c.df vel
      (Ioo_subset_Icc_self hz) (Ioo_subset_Icc_self hx)
  exact ⟨c.localBound x hx close,p x hx close⟩

theorem closed_increase (d : ∀ x ∈ Ioo a b, 0 < w x) :
    StrictMonoOn v (Icc a b) := by
  intro l hl r hr h
  obtain ⟨s,hs,eq⟩ := slope c.cv c.dv hl.1 h hr.2
  exact sub_pos.mp (eq.symm ▸ mul_pos (d s (Ioo_subset_Ioo hl.1 hr.2 hs)) (sub_pos.mpr h))

theorem increment (d : ∀ x ∈ Ioo a b, w x ≤ 3/2) {s r : ℝ}
    (l : a ≤ s) (h : s < r) (u : r ≤ b) :
    v r - v s ≤ 3/2 * (r-s) := by
  obtain ⟨j,hj,e⟩ := slope c.cv c.dv l h u
  rw [e]
  exact mul_le_mul_of_nonneg_right (d j (Ioo_subset_Ioo l u hj)) (sub_pos.mpr h).le

theorem parabola (d : ∀ x ∈ Ioo a b, w x ≤ 3/2)
    (ht : t ∈ Ioo a b) (stat : v t = 0)
    {s : ℝ} (hs : s ∈ Icc a b) : f s ≤ f t + 3/4 * (s-t)^2 := by
  let g (x : ℝ) := f x - 3/4*(x-t)^2
  let u (x : ℝ) := v x - 3/2*(x-t)
  have cont : ContinuousOn g (Icc a b) :=
    c.cf.sub (continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).pow 2))
  have der (x : ℝ) (hx : x ∈ Ioo a b) : HasDerivAt g (u x) x := by
    have H := (c.df x hx).sub ((((hasDerivAt_id' x).sub_const t).pow 2).const_mul (3/4))
    simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one] at H
    exact (show v x - 3/4*(2*(x-t)) = u x by dsimp [u]; ring) ▸ H
  have le : g s ≤ g t := by
    rcases lt_trichotomy s t with h|h|h
    · obtain ⟨j,hj,e⟩ := slope cont der hs.1 h ht.2.le
      have q : 0 ≤ u j := by
        dsimp only [u]
        linarith only [c.increment d (hs.1.trans hj.1.le) hj.2 ht.2.le,stat]
      exact sub_nonneg.mp (e.symm ▸ mul_nonneg q (sub_pos.mpr h).le)
    · exact le_of_eq (congrArg g h)
    · obtain ⟨j,hj,e⟩ := slope cont der ht.1.le h hs.2
      have q : u j ≤ 0 := by
        dsimp only [u]
        linarith only [c.increment d ht.1.le hj.1 (hj.2.le.trans hs.2),stat]
      exact sub_nonpos.mp (e.symm ▸ mul_nonpos_of_nonpos_of_nonneg q (sub_pos.mpr h).le)
  simp only [g,sub_self,zero_pow (by decide : 2 ≠ 0),mul_zero,sub_zero] at le
  exact sub_le_iff_le_add.mp le

/-- If the minimum value is nonpositive, the year must contain
enough time for a descent from the left and a rise to the right. -/
theorem time_needed (d : ∀ x ∈ Ioo a b, 0 < w x ∧ w x ≤ 3/2)
    (ht : t ∈ Ioo a b) (stat : v t = 0) (low : f t ≤ 0) :
    v a < 0 ∧ 0 < v b ∧
    3*f a + (v a)^2 ≤ 3*(-v a)*(t-a) ∧
    3*f b + (v b)^2 ≤ 3*v b*(b-t) := by
  have up := fun x hx ↦ (d x hx).2
  have inc := c.closed_increase (fun x hx ↦ (d x hx).1)
  have L : v a < 0 := (inc (left_mem_Icc.mpr (ht.1.trans ht.2).le)
    (Ioo_subset_Icc_self ht) ht.1).trans_eq stat
  have R : 0 < v b := stat.symm.trans_lt (inc (Ioo_subset_Icc_self ht)
    (right_mem_Icc.mpr (ht.1.trans ht.2).le) ht.2)
  refine ⟨L,R,?_,?_⟩
  · let s := t + 2/3*v a
    have l : a ≤ s := by
      dsimp [s]
      linarith only [c.increment up le_rfl ht.1 ht.2.le,stat]
    have r : s ≤ b := by dsimp [s]; linarith only [ht.2,L]
    have foot : v a * (s-a) ≤ f s - f a := by
      rcases l.eq_or_lt with h|h
      · rw [← h,sub_self,mul_zero,sub_self]
      obtain ⟨j,hj,e⟩ := slope c.cf c.df le_rfl h r
      rw [e]
      have m := inc (left_mem_Icc.mpr (l.trans r))
        ⟨hj.1.le,hj.2.le.trans r⟩ hj.1
      exact mul_le_mul_of_nonneg_right m.le (sub_pos.mpr h).le
    have par := c.parabola up ht stat (show s ∈ Icc a b from ⟨l,r⟩)
    dsimp [s] at foot par
    linarith only [foot,par,low]
  · let s := t + 2/3*v b
    have l : a ≤ s := by dsimp [s]; linarith only [ht.1,R]
    have r : s ≤ b := by
      dsimp [s]
      linarith only [c.increment up ht.1.le ht.2 le_rfl,stat]
    have foot : f b - f s ≤ v b * (b-s) := by
      rcases r.eq_or_lt with h|h
      · rw [h,sub_self,sub_self,mul_zero]
      obtain ⟨j,hj,e⟩ := slope c.cf c.df l h le_rfl
      rw [e]
      have m := inc ⟨l.trans hj.1.le,hj.2.le⟩
        (right_mem_Icc.mpr (l.trans r)) hj.2
      exact mul_le_mul_of_nonneg_right m.le (sub_pos.mpr h).le
    have par := c.parabola up ht stat (show s ∈ Icc a b from ⟨l,r⟩)
    dsimp [s] at foot par
    linarith only [foot,par,low]

end Bend
end SS9L.Two
end
end
