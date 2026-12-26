/-
Copyright (c) 2026. All rights reserved.
-/
module
public import SS9Wide.Unique
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A sufficient test that permits orbital phase drift

Only Neptune and Pluto require a relative distance check. For every other
pair, radial shells from the two individual osculating orbits suffice.
All constants refer to the original SS9 physical units and masses.
-/
@[expose] public section
noncomputable section
namespace SS9Wide.Elements
open SS9 SS9.Edge SS9.Bands SS9.ExtendedAxis SS9L Set

def tolerance (i : Fin 9) : ℝ :=
  if i.val < 4 then 1/200 else if i.val < 8 then 1/100 else 1/50

def permille : ℕ → ℕ
  | 0 => 270
  | 1 => 65
  | 2 => 60
  | 3 => 160
  | 4 => 90
  | 5 => 120
  | 6 => 95
  | 7 => 45
  | _ => 280

def cap (i : Fin 9) : ℝ := (permille i.val : ℝ) / 1000

/-- Squared specific angular momentum, using its Gram determinant. -/
def angular (i : Fin 9) (x : State 3) : ℝ :=
  sqLen (x.1 i) * sqLen (x.2 i) - dot (x.1 i) (x.2 i) ^ 2

def eccentricitySq (i : Fin 9) (x : State 3) : ℝ :=
  1 - alpha i x * angular i x / mu i

def energy (i : Fin 9) (x : State 3) : ℝ := standard i * alpha i x

structure Guard (x : State 3) : Prop where
  size : ∀ i, |energy i x - 1| ≤ tolerance i
  shape : ∀ i, eccentricitySq i x ≤ cap i ^ 2
  outer : 13 < len (x.1 7 - x.1 8)

theorem table_ok (i : Fin 9) :
    0 ≤ cap i ∧ cap i < 1 ∧ 0 < 1 - tolerance i ∧ 0 < 1 + tolerance i ∧
    97/100*standard i ≤ standard i / (1 + tolerance i) ∧
    standard i / (1 - tolerance i) ≤ 103/100*standard i ∧
    lowerAU i.val + 1/1000 < standard i / (1 + tolerance i) * (1 - cap i) ∧
    standard i / (1 - tolerance i) * (1 + cap i) < upperAU i.val := by
  fin_cases i <;>
    norm_num [cap,permille,tolerance,standard,AxisRead.reference,lowerAU,upperAU,low,high]

variable {x : State 3}

theorem Guard.axis (g : Guard x) (i : Fin 9) :
    0 < alpha i x ∧ standard i / (1+tolerance i) ≤ semimajor i x ∧
      semimajor i x ≤ standard i / (1-tolerance i) := by
  obtain ⟨_,_,pl,ph,_⟩ := table_ok i
  have pair := abs_le.mp (g.size i)
  unfold energy at pair
  have pos : 0 < alpha i x := pos_of_mul_pos_right
    (by linarith only [pair.1,pl] : 0 < standard i * alpha i x) (table i).1.le
  refine ⟨pos,?_,?_⟩
  · rw [semimajor,div_le_div_iff₀ ph pos]
    linarith only [pair.2]
  · rw [semimajor,div_le_div_iff₀ pos pl]
    linarith only [pair.1]

theorem Guard.within (g : Guard x) : Within x := by
  intro i
  obtain ⟨p,l,r⟩ := g.axis i
  obtain ⟨_,_,_,_,a,b,_⟩ := table_ok i
  exact ⟨p,a.trans l,r.trans b⟩

theorem eccentricity_radial (i : Fin 9) (h : 0 < alpha i x) :
    eccentricitySq i x = (1 - len (x.1 i) * alpha i x)^2 +
      alpha i x * dot (x.1 i) (x.2 i)^2 / mu i := by
  have p := mu_pos i
  have z : 0 < len (x.1 i) := by
    refine lt_of_le_of_ne (len_nonneg _) ?_
    intro eq
    unfold alpha at h
    rw [← eq,div_zero] at h
    linarith only [h,div_nonneg (sq_nonneg' (x.2 i)) p.le]
  unfold eccentricitySq angular alpha
  rw [← len_sq (x.1 i)]
  field_simp
  ring

theorem Guard.radial_margin (g : Guard x) (i : Fin 9) :
    lowerAU i.val + 1/1000 < len (x.1 i) ∧ len (x.1 i) < upperAU i.val := by
  obtain ⟨p,l,r⟩ := g.axis i
  obtain ⟨c,d,_,_,_,_,a,b⟩ := table_ok i
  have k := g.shape i
  rw [eccentricity_radial i p] at k
  have er : |1 - len (x.1 i) * alpha i x| ≤ cap i := by
    apply le_of_sq_le_sq _ c
    rw [sq_abs]
    exact (le_add_of_nonneg_right (div_nonneg
      (mul_nonneg p.le (sq_nonneg _)) (mu_pos i).le)).trans k
  have ex := abs_le.mp er
  have mid : len (x.1 i) * alpha i x * semimajor i x = len (x.1 i) := by
    unfold semimajor
    field_simp
  have hp := one_div_pos.mpr p
  have left := mul_le_mul_of_nonneg_right
    (show 1 - cap i ≤ len (x.1 i) * alpha i x by linarith only [ex.2]) hp.le
  have right := mul_le_mul_of_nonneg_right
    (show len (x.1 i) * alpha i x ≤ 1 + cap i by linarith only [ex.1]) hp.le
  unfold semimajor at mid l r
  constructor
  · linarith only [a,mid,left,mul_le_mul_of_nonneg_right l (sub_nonneg.mpr d.le)]
  · linarith only [b,mid,right,mul_le_mul_of_nonneg_right r (by linarith only [c] : 0 ≤ 1+cap i)]

theorem Guard.radial (g : Guard x) (i : Fin 9) :
    lowerAU i.val < len (x.1 i) ∧ len (x.1 i) < upperAU i.val :=
  ⟨by linarith only [(g.radial_margin i).1],(g.radial_margin i).2⟩

theorem pair_table : ∀ i j : Fin 9, i ≠ j →
    high i.val + high j.val ≤ high (pairIndex i j) ∧
    (low (pairIndex i j) + high i.val ≤ low j.val ∨
     low (pairIndex i j) + high j.val ≤ low i.val ∨
     (i = 7 ∧ j = 8) ∨ (i = 8 ∧ j = 7)) := by decide +kernel

theorem Guard.bands (g : Guard x) : InBands x.1 := by
  refine ⟨g.radial,?_⟩
  intro i j ne
  obtain ⟨h,lo⟩ := pair_table i j ne
  have u := g.radial i
  have v := g.radial j
  unfold lowerAU upperAU at u v ⊢
  constructor
  · rcases lo with a | b | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · have l : (low (pairIndex i j):ℝ) + high i.val ≤ low j.val := by exact_mod_cast a
      have t := triangle (x.1 j - x.1 i) (x.1 i)
      rw [sub_add_cancel,← neg_sub (x.1 i) (x.1 j),len_neg] at t
      linarith only [l,t,u.2,v.1]
    · have l : (low (pairIndex i j):ℝ) + high j.val ≤ low i.val := by exact_mod_cast b
      have t := triangle (x.1 i - x.1 j) (x.1 j)
      rw [sub_add_cancel] at t
      linarith only [l,t,v.2,u.1]
    · rw [neptune_pluto]
      norm_num [low]
      exact g.outer
    · rw [← neg_sub (x.1 7) (x.1 8),len_neg,show pairIndex 8 7 = 44 by decide]
      norm_num [low]
      exact g.outer
  · have l : (high i.val:ℝ) + high j.val ≤ high (pairIndex i j) := by exact_mod_cast h
    have t := triangle (x.1 i) (-x.1 j)
    rw [len_neg,← sub_eq_add_neg] at t
    linarith only [l,t,u.2,v.2]

end SS9Wide.Elements
end
end
