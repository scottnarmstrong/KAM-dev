/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Kepler.Osculating
public import KAM.Frozen.Planetary.Defs.KeplerAxis
public import KAM.Frozen.Planetary.Defs.KeplerEccVector
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! The two LP observables on the same canonical coordinates. -/

public section
noncomputable section
namespace SJSULP
open Set SJSUAnalysis SJSUAnalysis.Edge SJSUAnalysis.Orbital SJSUAnalysis.Canonical
open SJSUAnalysis.PlanarModel SJSUAnalysis.PlanarRecords
open KAM.Planetary (planeLength keplerAxis keplerEnergy keplerEccVector)

theorem sq_momentum (m : ℝ) (p : Vec 2) :
    sqLen ((1/m) • p) = (1/m)^2 * sqLen p := by
  rw [← dot_self,dot_smul,dot_smul_right,dot_self,sq,mul_assoc]

theorem energy (m : ℝ) (hm : 0 < m) (q p : Vec 2) (hq : 0 < len q) :
    2*(sqLen p/(2*m) - m/len q) = -m * alpha 1 q ((1/m) • p) := by
  rw [alpha,div_one,sq_momentum]
  field_simp
  ring

theorem eccentricity (m : ℝ) (hm : 0 < m) (q p : Vec 2) (hq : 0 < len q) :
    (sqLen p/m^2-1/len q) • q - (dot q p/m^2) • p = eccVec 1 q ((1/m) • p) := by
  ext i
  simp only [eccVec,sq_momentum,dot_smul_right,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
  field_simp

@[expose] def Elements (z : Phase 2) :=
  ∀ i, keplerEnergy ν z i < 0 ∧
    keplerAxis ν z i ∈ Icc (target i).lo (target i).hi ∧
    planeLength (keplerEccVector ν z i) ∈ Icc (target i).emin (target i).emax

theorem compare {z : Phase 2} (h : PlanarBridge.Elements ν μ bands z) :
    Elements z := by
  intro i
  let q := blocks z.1 i
  let p := blocks z.2 i
  let b := bary (blocks z.2) i
  have hn := scaling.positive i
  have hp := unperturbed h i
  have hq : 0 < len q := (finalAllowed i).peri.trans_le (state_bound h i).2.1
  have he : 2*keplerEnergy ν z i = -ν i * alpha 1 q b := energy _ hn q p hq
  have hv : keplerEccVector ν z i = eccVec 1 q b := eccentricity _ hn q p hq
  constructor
  · have key : 2*keplerEnergy ν z i < 0 := he.trans_lt (mul_neg_of_neg_of_pos (neg_neg_of_pos hn)
      hp.pos)
    exact neg_of_mul_neg_right key (by norm_num)
  constructor
  · have key := mul_div_mul_left 1 (alpha 1 q b) (neg_ne_zero.mpr hn.ne')
    rw [mul_one] at key
    rw [keplerAxis,he,key]
    exact hp.axis
  · rw [hv]
    exact hp.ecc

end SJSULP
