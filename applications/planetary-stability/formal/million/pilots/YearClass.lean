/-
Copyright (c) 2026. All rights reserved.
-/
module
public import YearBend
public import Mathlib.Data.Finset.Card
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Counting simple zeroes in a year

The proof treats opposite endpoint signs, two negative endpoints
and two positive endpoints separately. For the last case the
derivatives also matter.
-/
@[expose] public section
noncomputable section
namespace SS9L.Two
open Set

structure Count (f v : ℝ → ℝ) (a b : ℝ) (n : ℕ) : Prop where
  left : f a ≠ 0
  right : f b ≠ 0
  roots : ∃ s : Finset ℝ, s.card = n ∧
    (∀ t, t ∈ s ↔ t ∈ Icc a b ∧ f t = 0) ∧
    ∀ t ∈ s, v t ≠ 0 ∧ HasDerivAt f (v t) t

variable {f v w : ℝ → ℝ} {a b d t : ℝ} {n m : ℕ}

theorem Count.join (x : Count f v a b n) (y : Count f v b d m)
    (l : a ≤ b) (r : b ≤ d) : Count f v a d (n+m) := by
  obtain ⟨s,ns,hs,us⟩ := x.roots
  obtain ⟨u,nu,hu,uu⟩ := y.roots
  have disjoint : Disjoint s u := by
    refine Finset.disjoint_left.mpr ?_
    intro z hz h
    obtain ⟨⟨_,p⟩,q⟩ := (hs z).mp hz
    have e := le_antisymm p ((hu z).mp h).1.1
    exact x.right (e ▸ q)
  refine ⟨x.left,y.right,s ∪ u,by rw [Finset.card_union_of_disjoint disjoint,ns,nu],?_,?_⟩
  · intro z
    rw [Finset.mem_union,hs,hu]
    constructor
    · rintro (⟨⟨p,q⟩,z0⟩|⟨⟨p,q⟩,z0⟩)
      · exact ⟨⟨p,q.trans r⟩,z0⟩
      · exact ⟨⟨l.trans p,q⟩,z0⟩
    · rintro ⟨⟨p,q⟩,z0⟩
      rcases le_total z b with h|h
      · exact Or.inl ⟨⟨p,h⟩,z0⟩
      · exact Or.inr ⟨⟨h,q⟩,z0⟩
  · intro z hz
    exact (Finset.mem_union.mp hz).elim (us z) (uu z)

namespace Bend

theorem none (left : f a ≠ 0) (right : f b ≠ 0)
    (no : ∀ t ∈ Ioo a b, f t ≠ 0) : Count f v a b 0 := by
  refine ⟨left,right,∅,rfl,?_,by simp⟩
  intro t
  simp only [Finset.notMem_empty,false_iff]
  rintro ⟨⟨p,q⟩,z⟩
  exact no t ⟨p.lt_of_ne (by rintro rfl; exact left z),
    q.lt_of_ne (by rintro rfl; exact right z)⟩ z

variable (c : Bend f v w a b)
include c

theorem moving {z : ℝ} (hz : z ∈ Ioo a b) (zero : f z = 0)
    (negative : f a < 0 ∨ f b < 0) : v z ≠ 0 := by
  intro stat
  have inc := c.speed_increases (c.localize hz zero ⟨z,hz,stat⟩)
  rcases negative with h|h
  · obtain ⟨j,hj,e⟩ := slope c.cf c.df le_rfl hz.1 hz.2.le
    have d := inc (Ioo_subset_Ioo le_rfl hz.2.le hj) hz hj.2
    rw [stat] at d
    linarith only [e,zero,h,mul_neg_of_neg_of_pos d (sub_pos.mpr hz.1)]
  · obtain ⟨j,hj,e⟩ := slope c.cf c.df hz.1.le hz.2 le_rfl
    have d := inc hz (Ioo_subset_Ioo hz.1.le le_rfl hj) hj.1
    rw [stat] at d
    linarith only [e,zero,h,mul_pos d (sub_pos.mpr hz.2)]

theorem opposite (signs : f a < 0 ∧ 0 < f b ∨ 0 < f a ∧ f b < 0) :
    Count f v a b 1 := by
  have h : a ≤ b := by linarith only [c.year]
  have zero : ∃ z ∈ Ioo a b, f z = 0 := by
    rcases signs with ⟨l,r⟩|⟨l,r⟩
    · exact intermediate_value_Ioo h c.cf (show (0:ℝ) ∈ Ioo (f a) (f b) from ⟨l,r⟩)
    · exact intermediate_value_Ioo' h c.cf (show (0:ℝ) ∈ Ioo (f b) (f a) from ⟨r,l⟩)
  obtain ⟨z,hz,fz⟩ := zero
  have left : f a ≠ 0 := signs.elim (fun h ↦ h.1.ne) (fun h ↦ h.1.ne')
  have right : f b ≠ 0 := signs.elim (fun h ↦ h.2.ne') (fun h ↦ h.2.ne)
  have neg : f a < 0 ∨ f b < 0 := signs.imp And.left And.right
  refine ⟨left,right,{z},Finset.card_singleton z,?_,?_⟩
  · intro t
    rw [Finset.mem_singleton]
    refine ⟨fun e ↦ e.symm ▸ ⟨Ioo_subset_Icc_self hz,fz⟩,?_⟩
    rintro ⟨⟨l,r⟩,ft⟩
    have ht : t ∈ Ioo a b := ⟨l.lt_of_ne (by rintro rfl; exact left ft),
      r.lt_of_ne (by rintro rfl; exact right ft)⟩
    have no (g : 0 < f a ∧ 0 < f b) : False :=
      neg.elim (not_lt.mpr g.1.le) (not_lt.mpr g.2.le)
    rcases lt_trichotomy t z with h|h|h
    · exact (no (c.precise ht hz h ft fz).2.2.2).elim
    · exact h
    · exact (no (c.precise hz ht h fz ft).2.2.2).elim
  · intro t ht
    rw [Finset.mem_singleton.mp ht]
    exact ⟨c.moving hz fz neg,c.df z hz⟩

theorem negative (left : f a < 0) (right : f b < 0) : Count f v a b 0 := by
  apply none left.ne right.ne
  intro z hz fz
  obtain ⟨l,hl,L⟩ := slope c.cf c.df le_rfl hz.1 hz.2.le
  obtain ⟨r,hr,R⟩ := slope c.cf c.df hz.1.le hz.2 le_rfl
  have p : 0 < v l := pos_of_mul_pos_left (L ▸ sub_pos.mpr (left.trans_eq fz.symm))
    (sub_pos.mpr hz.1).le
  have q : v r < 0 := neg_of_mul_neg_left (R ▸ sub_neg.mpr (right.trans_eq fz.symm))
    (sub_pos.mpr hz.2).le
  have lr := hl.2.trans hr.1
  obtain ⟨s,hs,stat⟩ := intermediate_value_Ioo' lr.le
    (c.cv.mono (Icc_subset_Icc hl.1.le hr.2.le))
    (show (0:ℝ) ∈ Ioo (v r) (v l) from ⟨q,p⟩)
  have inc := c.speed_increases
    (c.localize hz fz ⟨s,Ioo_subset_Ioo hl.1.le hr.2.le hs,stat⟩)
  exact not_lt.mpr (q.trans p).le
    (inc (Ioo_subset_Ioo le_rfl hz.2.le hl) (Ioo_subset_Ioo hz.1.le le_rfl hr) lr)

theorem twin (l : 0 < f a) (r : 0 < f b) (near : f b ≤ 1/1000)
    (out : 3/20 ≤ v b) : Count f v a b 2 := by
  let s := b - 1/64
  have as' : a < s := by dsimp [s]; linarith only [c.year]
  have sb : s < b := by dsimp [s]; linarith
  obtain ⟨j,hj,e⟩ := slope c.cf c.df as'.le sb le_rfl
  obtain ⟨k,hk,h⟩ := slope c.cv c.dv (as'.trans hj.1).le hj.2 le_rfl
  have M := (abs_le.mp (c.globalBound k (Ioo_subset_Ioo
    (as'.trans hj.1).le le_rfl hk))).2
  have vel := mul_le_mul_of_nonneg_right M (sub_pos.mpr hj.2).le
  have low : f s < 0 := by
    have d := hj.1
    dsimp [s] at d e ⊢
    linarith only [d,e,h,near,out,vel]
  obtain ⟨x,hx,ex⟩ := intermediate_value_Ioo' as'.le
    (c.cf.mono (Icc_subset_Icc le_rfl sb.le))
    (show (0:ℝ) ∈ Ioo (f s) (f a) from ⟨low,l⟩)
  obtain ⟨y,hy,ey⟩ := intermediate_value_Ioo sb.le
    (c.cf.mono (Icc_subset_Icc as'.le le_rfl))
    (show (0:ℝ) ∈ Ioo (f s) (f b) from ⟨low,r⟩)
  have X : x ∈ Ioo a b := Ioo_subset_Ioo le_rfl sb.le hx
  have Y : y ∈ Ioo a b := Ioo_subset_Ioo as'.le le_rfl hy
  have lt := hx.2.trans hy.1
  obtain ⟨p,q,z,_⟩ := c.precise X Y lt ex ey
  refine ⟨l.ne',r.ne',{x,y},by simp [lt.ne],?_,?_⟩
  · intro j
    rw [Finset.mem_insert,Finset.mem_singleton]
    constructor
    · rintro (rfl|rfl)
      · exact ⟨Ioo_subset_Icc_self X,ex⟩
      · exact ⟨Ioo_subset_Icc_self Y,ey⟩
    · exact fun h ↦ (z _ h.1).mp h.2
  · intro j hj
    rw [Finset.mem_insert,Finset.mem_singleton] at hj
    rcases hj with rfl|rfl
    · exact ⟨p.ne,c.df _ X⟩
    · exact ⟨q.ne',c.df _ Y⟩

/-- The measured bounds exclude a stationary point at or below zero.
A year is too short to descend and rise with the permissible curvature. -/
theorem clear (u : Upper f w a b) (l : 0 < f a) (r : 0 < f b)
    {A B P Q : ℝ} (pv : -v a ≤ A) (qv : v b ≤ B)
    (pa : P ≤ 3*f a + (v a)^2) (qb : Q ≤ 3*f b + (v b)^2)
    (check : A ≤ 0 ∨ B ≤ 0 ∨ 3*A*B < P*B + Q*A) :
    Count f v a b 0 := by
  apply none l.ne' r.ne'
  intro z hz fz
  obtain ⟨s,hs,min⟩ := isCompact_Icc.exists_isMinOn ⟨z,Ioo_subset_Icc_self hz⟩ c.cf
  have low : f s ≤ 0 := (min (Ioo_subset_Icc_self hz)).trans_eq fz
  have L : a < s := hs.1.lt_of_ne (by rintro rfl; exact not_lt.mpr low l)
  have R : s < b := hs.2.lt_of_ne (by rintro rfl; exact not_lt.mpr low r)
  have stat := (min.isLocalMin (Icc_mem_nhds L R)).hasDerivAt_eq_zero (c.df s ⟨L,R⟩)
  have d := c.localized u hz fz ⟨L,R⟩ stat
  obtain ⟨p,q,U,V⟩ := c.time_needed d ⟨L,R⟩ stat low
  have aa := (neg_pos.mpr p).trans_le pv
  have bb := q.trans_le qv
  rcases check with check|check|check
  · exact not_le.mpr aa check
  · exact not_le.mpr bb check
  · have x := mul_le_mul_of_nonneg_right
      ((pa.trans U).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left pv (by norm_num : (0:ℝ) ≤ 3)) (sub_pos.mpr L).le)) bb.le
    have y := mul_le_mul_of_nonneg_right
      ((qb.trans V).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left qv (by norm_num : (0:ℝ) ≤ 3)) (sub_pos.mpr R).le)) aa.le
    have e : 3*A*(s-a)*B + 3*B*(b-s)*A = 3*A*B := by rw [c.year]; ring
    exact not_le.mpr check ((add_le_add x y).trans_eq e)

end Bend
end SS9L.Two
end
end
