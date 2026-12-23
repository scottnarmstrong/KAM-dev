/-
Copyright (c) 2026. All rights reserved.
-/
module
public import SS9L.SizeRead
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
public import Mathlib.Analysis.Real.Sqrt

/-!
# Stability of the Boolean test for heliocentric energy

Positions are in AU and velocities are divided by 32. The comparison
is with real-valued radii and speeds. The state passed to the actual
test has integer entries. Its reciprocal uses integer square root.
-/
@[expose] public section
noncomputable section
namespace SS9L.EnergyMargin
open SS9 SS9.Bands SS9L.AxisRead
open SS9.Wide (Node weight solarNum solarDen denom)

private theorem floor_bounds (q : ℚ) (pos : 0 < q) :
    (q:ℝ) * (reciprocal q:ℝ)^2 ≤ 1 ∧
    1 < (q:ℝ) * ((reciprocal q:ℝ) + 1/2^56)^2 := by
  let c := (2^112 * q.den) / q.num.toNat
  have P := Rat.num_pos.mpr pos
  have small : 0 < q.num.toNat := by omega
  have l := (Nat.le_div_iff_mul_le small).mp (Nat.sqrt_le c)
  have r := (Nat.div_lt_iff_lt_mul small).mp (Nat.lt_succ_sqrt c)
  have a : (c.sqrt:ℝ) * c.sqrt * q.num.toNat ≤ 2^112 * (q.den:ℝ) := by
    exact_mod_cast l
  have b : 2^112 * (q.den:ℝ) < ((c.sqrt:ℝ)+1) * (c.sqrt+1) * q.num.toNat := by
    exact_mod_cast r
  have d : 0 < (q.den:ℝ) := by exact_mod_cast q.den_pos
  have idq : (q:ℝ) * q.den = q.num.toNat := by
    have H := congrArg (fun x : ℚ ↦ (x:ℝ)) (Rat.num_div_den q)
    push_cast at H
    rw [← H,div_mul_cancel₀ _ d.ne',← Int.cast_natCast,Int.toNat_of_nonneg P.le]
  have eq : (reciprocal q:ℝ) = (c.sqrt:ℝ) / 2^56 := by
    unfold reciprocal
    push_cast
    rfl
  rw [eq]
  rw [← idq] at a b
  constructor
  · apply le_of_mul_le_mul_right _ d
    linarith only [a]
  · apply lt_of_mul_lt_mul_right _ d.le
    linarith only [b]

private theorem approximation (q : ℚ) (r : ℝ)
    (lo : 1/4 ≤ r) (hi : r ≤ 53) (sq : r^2 = (q:ℝ)) :
    0 < (reciprocal q:ℝ) ∧ (reciprocal q:ℝ) ≤ 4 ∧
    -(1/10^14) ≤ (q:ℝ)*(reciprocal q:ℝ)^2-1 ∧
    (q:ℝ)*(reciprocal q:ℝ)^2-1 ≤ 1/10^14 ∧
    |(reciprocal q:ℝ) - 1/r| ≤ 1/2^56 := by
  have rp : 0 < r := by linarith only [lo]
  have qp : 0 < q := by
    apply (Rat.cast_pos (K := ℝ)).mp
    rw [← sq]
    positivity
  have bn : 0 ≤ (reciprocal q:ℝ) := by unfold reciprocal; positivity
  obtain ⟨l,u⟩ := floor_bounds q qp
  rw [← sq,← mul_pow] at l u
  have g : r*(reciprocal q:ℝ) ≤ 1 := by nlinarith only [l]
  have k : 1 < r*((reciprocal q:ℝ)+1/2^56) := by
    have pos : 0 < r*((reciprocal q:ℝ)+1/2^56) := by positivity
    nlinarith only [u,pos]
  refine ⟨?_,?_,?_,?_,abs_le.mpr ⟨?_,?_⟩⟩
  · apply pos_of_mul_pos_right _ rp.le
    linarith only [k,hi]
  · nlinarith only [g,mul_le_mul_of_nonneg_right lo bn]
  · rw [← sq,← mul_pow]
    nlinarith only [k,hi,sq_nonneg (r*(reciprocal q:ℝ)-1)]
  · rw [← sq,← mul_pow]
    linarith only [l]
  · apply le_of_mul_le_mul_left _ rp
    rw [mul_sub,mul_one_div_cancel rp.ne']
    linarith only [k]
  · apply le_of_mul_le_mul_left _ rp
    rw [mul_sub,mul_one_div_cancel rp.ne']
    linarith only [g,rp]

/-- The real control quantities are a radius, an instantaneous
speed divided by 32 and a relative inverse axis. -/
def ratio (r u G A : ℝ) : ℝ := (2/r - u^2/G)*A

structure Region (r u G A : ℝ) : Prop where
  positive : 0 ≤ u
  lower : 27/100 ≤ r
  upper : r ≤ 52
  mass_lo : 38/1000 ≤ G
  mass_hi : G ≤ 4/100
  ref_pos : 0 < A
  ref_max : A ≤ 40
  ref_rad : A ≤ 2*r
  energy_low : 985/1000 ≤ ratio r u G A
  energy_high : ratio r u G A ≤ 1015/1000

theorem Region.speeds {r u G A : ℝ} (h : Region r u G A) :
    u ≤ 1 ∧ u * A ≤ 51/20 := by
  have P : 0 < G := by linarith only [h.mass_lo]
  have R : 0 < r := by linarith only [h.lower]
  have Q : 0 < 2/r - u^2/G := by
    exact pos_of_mul_pos_left (lt_of_lt_of_le (by norm_num) h.energy_low) h.ref_pos.le
  have c := (div_lt_div_iff₀ P R).mp (sub_pos.mp Q)
  have f : u^2*r ≤ 8/100 := by linarith only [c,h.mass_hi]
  constructor
  · nlinarith only [mul_le_mul_of_nonneg_left h.lower (sq_nonneg u),f]
  · have g : u^2*A ≤ 16/100 := by
      linarith only [mul_le_mul_of_nonneg_left h.ref_rad (sq_nonneg u),f]
    have w := mul_le_mul g h.ref_max h.ref_pos.le (by norm_num)
    nlinarith only [w,sq_nonneg (u*A-51/20)]

/-- The tolerances are 0.00003 AU in radius and 0.00096 AU per
Julian year in speed. -/
def tol : ℝ := 3/100000

variable {r u G A r' u' b : ℝ}

theorem Region.potential (h : Region r u G A) (hr : |r'-r| ≤ tol) :
    |(2/r' - 2/r)*A| ≤ 48/100000 := by
  have P : 0 < r := by linarith only [h.lower]
  have Q : 1/4 ≤ r' := by
    unfold tol at hr
    linarith only [h.lower,(abs_le.mp hr).1]
  have T : 0 < r' := by linarith only [Q]
  have id : (2/r'-2/r)*A = 2*(r-r')*A / (r'*r) := by
    field_simp
  rw [id,abs_div,abs_of_pos (mul_pos T P),abs_mul,abs_of_pos h.ref_pos,abs_mul,
      abs_of_pos (show (0:ℝ) < 2 by norm_num),abs_sub_comm]
  apply (div_le_iff₀ (mul_pos T P)).mpr
  unfold tol at hr
  linarith only [mul_le_mul_of_nonneg_right hr h.ref_pos.le,h.ref_rad,
    mul_le_mul_of_nonneg_right Q P.le]

theorem Region.kinetic (h : Region r u G A) (hu : |u'-u| ≤ tol) (pos : 0 ≤ u') :
    |(u'^2/G-u^2/G)*A| ≤ 41/10000 := by
  have P : 0 < G := by linarith only [h.mass_lo]
  unfold tol at hu
  have high : (u'+u)*A ≤ 511/100 := by
    linarith only [h.speeds.2, mul_le_mul_of_nonneg_right (abs_le.mp hu).2 h.ref_pos.le,h.ref_max]
  rw [← sub_div, sq_sub_sq, div_mul_eq_mul_div, abs_div,abs_of_pos P,
    mul_comm (u'+u),mul_assoc,abs_mul,
      abs_of_nonneg (mul_nonneg (add_nonneg pos h.positive) h.ref_pos.le)]
  apply (div_le_iff₀ P).mpr
  linarith only [mul_le_mul hu high (mul_nonneg (add_nonneg pos h.positive) h.ref_pos.le)
    (by norm_num),h.mass_lo]

theorem Region.energy (h : Region r u G A) (hr : |r'-r| ≤ tol)
    (hu : |u'-u| ≤ tol) (pos : 0 ≤ u') (hb : |b-1/r'| ≤ 1/2^56) :
    98/100 ≤ (2*b-u'^2/G)*A ∧ (2*b-u'^2/G)*A ≤ 102/100 := by
  have E := mul_le_mul hb h.ref_max h.ref_pos.le (by norm_num)
  rw [← abs_of_pos h.ref_pos,← abs_mul] at E
  obtain ⟨p,q⟩ := abs_le.mp (h.potential hr)
  obtain ⟨c,d⟩ := abs_le.mp (h.kinetic hu pos)
  obtain ⟨e,f⟩ := abs_le.mp E
  have l := h.energy_low
  have m := h.energy_high
  unfold ratio at l m
  rw [show 2/r' = 2*(1/r') by ring] at p q
  constructor <;> linarith only [p,q,c,d,e,f,l,m]

def lengthAt (v : Node) (i j : Nat) : ℝ := Real.sqrt (square v i j:ℝ)

theorem lengthAt_sq (v : Node) (i j : Nat) : lengthAt v i j ^ 2 = (square v i j:ℝ) := by
  apply Real.sq_sqrt
  unfold square
  push_cast
  positivity

private theorem component_le (v : Node) (i j a : Nat) (ha : a < 3) :
    |(component v i j a:ℝ)| ≤ lengthAt v i j := by
  apply le_of_sq_le_sq _ (show 0 ≤ lengthAt v i j from Real.sqrt_nonneg _)
  rw [sq_abs,lengthAt_sq]
  unfold square
  push_cast
  have H : a = 0 ∨ a = 1 ∨ a = 2 := by omega
  rcases H with rfl | rfl | rfl <;> nlinarith only [
    sq_nonneg (component v i j 0:ℝ),sq_nonneg (component v i j 1:ℝ),sq_nonneg (component v i j 2:ℝ)]

def scaleAU (i : Nat) : ℝ := (reference i:ℝ) / 1000

private theorem full {f : Nat → Bool} {n : Nat} (h : ∀ i < n, f i = true) :
    every f n = true := by
  induction n with
  | zero => rfl
  | succ k ih => exact Bool.and_eq_true_iff.mpr ⟨h k (by omega),ih fun i hi ↦ h i (by omega)⟩

theorem size_of_region {i : Nat} {v : Node}
    (h : Region r u (mass i:ℝ) (scaleAU i))
    (hr : |lengthAt v i 0 - r| ≤ tol) (hu : |lengthAt v i 1 - u| ≤ tol) :
    size v i = true := by
  have T := hr
  have U := hu
  unfold tol at T U
  have small : lengthAt v i 1 ≤ 2 := by linarith only [h.speeds.1,(abs_le.mp U).2]
  have low : 1/4 ≤ lengthAt v i 0 := by linarith only [h.lower,(abs_le.mp T).1]
  have top : lengthAt v i 0 ≤ 53 := by linarith only [h.upper,(abs_le.mp T).2]
  obtain ⟨bp,bl,el,eu,hb⟩ := approximation _ _ low top (lengthAt_sq v i 0)
  obtain ⟨a,b⟩ := h.energy hr hu (Real.sqrt_nonneg _) hb
  rw [lengthAt_sq] at a b
  unfold scaleAU at a b
  simp only [size,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · apply SS9L.EnergyMargin.full
    intro k hk
    simp only [decide_eq_true_eq,← Rat.cast_le (K := ℝ)]
    push_cast
    exact abs_le.mp ((component_le v i 1 k hk).trans small)
  · simp only [← Rat.cast_le (K := ℝ),← Rat.cast_lt (K := ℝ)]
    push_cast
    exact ⟨bp,bl,el,eu,by linarith only [a],by linarith only [b]⟩

/-- The constants use the same gravitational parameter as the evaluator. -/
theorem specifications (i : Nat) (hi : i < 9) :
    38/1000 ≤ (mass i:ℝ) ∧ (mass i:ℝ) ≤ 4/100 ∧
    0 < scaleAU i ∧ scaleAU i ≤ 40 ∧
    scaleAU i ≤ 2*((low i:ℝ)/10^6) ∧
    27/100 ≤ (low i:ℝ)/10^6 ∧ (high i:ℝ)/10^6 ≤ 52 := by
  let j : Fin 9 := ⟨i,hi⟩
  have H : ∀ k : Fin 9, 38/1000 ≤ (mass k:ℝ) ∧ (mass k:ℝ) ≤ 4/100 ∧
      0 < scaleAU k ∧ scaleAU k ≤ 40 ∧
      scaleAU k ≤ 2*((low k:ℝ)/10^6) ∧
      27/100 ≤ (low k:ℝ)/10^6 ∧ (high k:ℝ)/10^6 ≤ 52 := by
    intro k
    fin_cases k <;> norm_num [mass,weight,solarNum,solarDen,denom,reference,scaleAU,low,high]
  exact H j

theorem test_of_region {v : Node}
    (h : ∀ i < 9, ∃ r u, Region r u (mass i:ℝ) (scaleAU i) ∧
      |lengthAt v i 0 - r| ≤ tol ∧ |lengthAt v i 1 - u| ≤ tol) :
    AxisRead.test v = true := by
  apply full
  intro i hi
  obtain ⟨r,u,c,p,q⟩ := h i hi
  exact size_of_region c p q

end SS9L.EnergyMargin
end
end
