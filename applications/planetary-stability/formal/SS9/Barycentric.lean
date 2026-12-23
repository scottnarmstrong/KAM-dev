/-
Copyright (c) 2026. All rights reserved.
-/
module
public import SS9.Result
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The motion of all masses

A full configuration consists of a central mass and the orbiting systems.
The absolute force includes every unordered interaction. The initial
barycenter and total momentum are zero. The uniqueness assertion for the
absolute motion will include competitors with no barycenter hypothesis.
-/
@[expose] public section
noncomputable section
namespace SS9.Barycentric
open Edge

abbrev Full (n d : ℕ) := Vec d × Positions n d
abbrev Phase (n d : ℕ) := Full n d × Full n d

variable {n d : ℕ}

def total (c : Fin n → ℝ) : ℝ := 1 + ∑ i, c i

def weighted (c : Fin n → ℝ) (q : Positions n d) : Vec d := ∑ i, c i • q i

def solar (c : Fin n → ℝ) (q : Positions n d) : Vec d :=
  -(total c)⁻¹ • weighted c q

def barycenter (c : Fin n → ℝ) (u : Full n d) : Vec d := u.1 + weighted c u.2

def place (c : Fin n → ℝ) (q : Positions n d) : Full n d :=
  (solar c q, fun i ↦ q i + solar c q)

def relative (u : Full n d) : Positions n d := fun i ↦ u.2 i - u.1

def absolute (κ : ℝ) (c : Fin n → ℝ) (u : Full n d) : Full n d :=
  (∑ j, c j • gravity κ (u.2 j-u.1),
   fun i ↦ -gravity κ (u.2 i-u.1) - ∑ j ∈ Finset.univ.erase i, c j • gravity κ (u.2 i-u.2 j))

def placeMap (c : Fin n → ℝ) : Positions n d →L[ℝ] Full n d :=
  LinearMap.toContinuousLinearMap {
    toFun := place c
    map_add' := by
      intro q v
      simp only [place,solar,weighted,Pi.add_apply,smul_add,Finset.sum_add_distrib,Prod.mk_add_mk]
      congr 1
      funext i
      simp only [Pi.add_apply]
      abel
    map_smul' := by
      intro r q
      simp only [RingHom.id_apply,place,solar,weighted,Pi.smul_apply,Prod.smul_mk,
        Finset.smul_sum,smul_comm r]
      congr 1
      funext i
      simp only [Pi.smul_apply,smul_add,Finset.smul_sum,smul_comm r] }

def relativeMap (d : ℕ) : Full n d →L[ℝ] Positions n d :=
  LinearMap.toContinuousLinearMap {
    toFun := relative
    map_add' := by
      intro a b
      funext i
      simp only [relative,Prod.fst_add,Prod.snd_add,Pi.add_apply]
      abel
    map_smul' := by
      intro r x
      funext i
      simp only [RingHom.id_apply,relative,Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,smul_sub] }

theorem relative_place (c : Fin n → ℝ) (q : Positions n d) :
    relative (place c q) = q := by
  funext i
  exact add_sub_cancel_right _ _

theorem positive {c : Fin n → ℝ} (mass : MassBound c) : 0 < total c :=
  add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun i _ ↦ mass.nonneg i)

theorem at_rest {c : Fin n → ℝ} (mass : MassBound c) (q : Positions n d) :
    barycenter c (place c q) = 0 := by
  have H : total c • solar c q = -weighted c q := by
    rw [solar,smul_smul,mul_neg,mul_inv_cancel₀ (positive mass).ne',neg_smul,one_smul]
  rw [total,add_smul,one_smul] at H
  simp only [barycenter,place,weighted,smul_add,Finset.sum_add_distrib,← Finset.sum_smul]
  unfold weighted at H
  rw [add_left_comm, H]
  abel

theorem gravity_zero (κ : ℝ) : gravity κ (0 : Vec d) = 0 := smul_zero _

theorem reverse_gravity (κ : ℝ) (x y : Vec d) :
    gravity κ (y-x) = -gravity κ (x-y) := by
  rw [show y-x = -(x-y) by abel]
  simp only [gravity,Pi.neg_apply,neg_sq,smul_neg]

/-- Every mutual force occurs twice with opposite signs in the mass sum. -/
theorem cancel_pairs (κ : ℝ) (c : Fin n → ℝ) (q : Positions n d) :
    (∑ i, c i • ∑ j ∈ Finset.univ.erase i, c j • gravity κ (q i-q j)) = 0 := by
  have erase (i : Fin n) :
      ∑ j ∈ Finset.univ.erase i, c j • gravity κ (q i - q j) =
        ∑ j, c j • gravity κ (q i - q j) := by
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ _)]
    simp only [sub_self,gravity_zero,smul_zero,sub_zero]
  let a := fun i j ↦ c i • c j • gravity κ (q i - q j)
  have antisym (i j) : a i j = -a j i := by
    unfold a
    rw [reverse_gravity κ (q j) (q i),smul_neg,smul_neg,smul_comm]
  have H : (∑ i, ∑ j, a i j) = -(∑ i, ∑ j, a i j) := by
    conv_rhs => rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ antisym i j
  simp only [erase, Finset.smul_sum]
  change ∑ i, ∑ j, a i j = 0
  funext k
  have h := congrFun H k
  rw [Pi.neg_apply] at h
  change _ = (0:ℝ)
  linarith only [h]

theorem solar_law {c : Fin n → ℝ} (mass : MassBound c) (κ : ℝ) (q : Positions n d) :
    solar c (newton κ c q) = ∑ i, c i • gravity κ (q i) := by
  let b := ∑ i, c i • gravity κ (q i)
  have H : weighted c (newton κ c q) = -(total c • b) := by
    unfold weighted
    simp only [newton,smul_sub,smul_neg,Finset.sum_sub_distrib,Finset.sum_neg_distrib]
    rw [cancel_pairs,sub_zero,← Finset.sum_smul,total,add_smul,one_smul]
    unfold b
    abel
  unfold solar
  rw [H,smul_neg,neg_smul,neg_neg,smul_smul,inv_mul_cancel₀ (positive mass).ne',one_smul]

theorem relative_law (κ : ℝ) (c : Fin n → ℝ) (u : Full n d) :
    relative (absolute κ c u) = newton κ c (relative u) := by
  funext i
  simp only [relative,absolute,newton,sub_sub_sub_cancel_right]
  abel

theorem absolute_law {c : Fin n → ℝ} (mass : MassBound c) (κ : ℝ) (q : Positions n d) :
    place c (newton κ c q) = absolute κ c (place c q) := by
  apply Prod.ext
  · simpa only [absolute,place,add_sub_cancel_right] using solar_law mass κ q
  · funext i
    simp only [place,absolute,solar_law mass,newton,add_sub_cancel_right,add_sub_add_right_eq_sub]
    abel

end SS9.Barycentric
end
end
