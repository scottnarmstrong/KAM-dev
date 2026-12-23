/-
Copyright (c) 2026. All rights reserved.
-/
module
public import SS9L.PackedEdges
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Consequences of the packed pair tests
-/

@[expose] public section
noncomputable section
namespace SS9.Wide

theorem Batch.at_index {f : ℕ → Bool} {a b i : ℕ} (h : Batch f a b)
    (lo : a ≤ i) (hi : i < b) : f i = true := by
  induction h with
  | @rows l n test =>
    have t := Bands.every_at test (i-l) (by omega)
    rw [Nat.add_sub_of_le lo] at t
    exact t
  | @join l m u _ _ left right =>
    rcases lt_or_ge i m with x | x
    · exact left lo x
    · exact right x hi

namespace Piece
open Coeff Polynomial Bands Million Edge Set

variable {p : Piece} {i j : ℕ}

theorem range (good : p.field i j = true) {t : ℝ} (ht : t ∈ Icc 0 (p.width:ℝ)) :
    NominalRange (edge i j) (atLine (p.dir i j) t) := by
  simp only [field,Bool.and_eq_true] at good
  obtain ⟨_,_,lo,sign,hi⟩ := domain_bounds good.1.1
  have a := (Rat.cast_le (K := ℝ)).mpr lo
  have c := (Rat.cast_le (K := ℝ)).mpr hi
  have d := (Rat.cast_le (K := ℝ)).mpr sign
  push_cast at a c d
  have low := a.trans (lower_le _ ht)
  have high := (le_abs_self _).trans ((size_bound _ ht).trans c)
  rw [value_square] at low high
  constructor
  · apply le_of_sq_le_sq _ (len_nonneg _)
    rw [len_sq]
    exact le_trans (le_of_eq (by unfold lowerAU; ring)) low
  · apply le_of_sq_le_sq
    · rw [len_sq]
      exact high.trans_eq (by unfold upperAU; ring)
    · unfold upperAU
      linarith only [d]

theorem allowance_le (ok : p.domain i j = true) :
    (allowance (p.sq i j):ℚ) ≤ 1 + lower p.width (square (p.dir i j)) := by
  have pos := (domain_bounds ok).1
  have nonneg : 0 ≤ lower p.width (square (p.dir i j)) :=
    le_trans (by split <;> norm_num) pos
  simp only [domain,Bool.and_eq_true,decide_eq_true_eq] at ok
  have eq := (p.sq_rep i j).lower_eq p.pos_width ok.1.1.1.1.1.1
  have den : (0:ℚ) < fine := by exact_mod_cast fine_pos
  rw [Nat.cast_mul] at eq
  have nn : 0 ≤ (p.sq i j).lower large := by
    exact_mod_cast (show (0:ℚ) ≤ ((p.sq i j).lower large:ℚ) by
      rw [eq]; exact mul_nonneg nonneg (by positivity))
  rw [allowance,Nat.cast_add,Nat.cast_one]
  apply add_le_add_right
  have h := (Nat.cast_le (α := ℚ)).mpr
    (Nat.div_mul_le_self ((p.sq i j).lower large).toNat (fine^2))
  rw [Nat.cast_mul,Nat.cast_pow,
    ← Int.cast_natCast (R := ℚ) ((p.sq i j).lower large).toNat,Int.toNat_of_nonneg nn] at h
  rw [eq,← pow_two] at h
  exact le_of_mul_le_mul_right h (by positivity)

theorem edge_test (good : p.field i j = true) :
    EdgeTest (p.dir i j) (p.tidal i j) p.width solarMass
      (if j = 9 then 75/1000 else 159/10000)
      (if j = 9 then directLimits.solar else directLimits.pair)
      (if j = 9 then directLimits.js else directLimits.jp) := by
  simp only [field,Bool.and_eq_true] at good
  have amax := allowance_le good.1.1
  obtain ⟨lo,wo,_⟩ := domain_bounds good.1.1
  refine ⟨lo,wo,?_,?_⟩
  · have H := (p.radial_rep i j).check p.pos_width (by split <;> decide) good.1.2
    by_cases hj : j = 9 <;> simp only [hj,ite_true,ite_false,directLimits,solarMass] at lo H amax ⊢
    all_goals push_cast at H
    all_goals linarith only [lo,H,amax]
  · intro a u
    have H := (p.tide_rep i j a u).check p.pos_width (by split <;> decide)
      (every_at (every_at good.2 a.val a.isLt) u.val u.isLt)
    by_cases hj : j = 9 <;> simp only [hj,ite_true,ite_false,directLimits] at lo H amax ⊢
    all_goals push_cast at H
    all_goals linarith only [lo,H,amax]

variable {v w : Node}

theorem fields (tests : Passed p v w) (a c : ℕ) (ha : a < 9) (hc : c < 10) (ne : a ≠ c) :
    p.field a c = true := by
  have h := tests.fields.at_index (i := 10*a+c) (Nat.zero_le _) (by omega)
  simp only [interact,show (10*a+c)/10 = a by omega,show (10*a+c)%10 = c by omega,
    Bool.or_eq_true,beq_iff_eq] at h
  exact h.resolve_left ne

theorem sun_test (tests : Passed p v w) (a : Fin 9) :
    EdgeTest (p.segment.q a) (p.segment.solar a) p.width solarMass
      (75/1000) directLimits.solar directLimits.js := by
  have e := edge_test (fields tests a.val 9 a.isLt (by decide) a.isLt.ne)
  simpa only [dir,ite_true,segment] using e

theorem pair_test (tests : Passed p v w) (a c : Fin 9) (ne : a ≠ c) :
    EdgeTest (p.segment.q a - p.segment.q c) (p.segment.pair a c) p.width solarMass
      (159/10000) directLimits.pair directLimits.jp := by
  have e := edge_test (fields tests a.val c.val a.isLt (by omega) (fun h ↦ ne (Fin.ext h)))
  simpa only [dir,ite_eq_right c.isLt.ne,segment] using e

theorem nominal_bands (tests : Passed p v w) {t : ℝ} (ht : t ∈ Icc 0 (p.width:ℝ)) :
    NominalBands (read p.segment.q t) := by
  constructor
  · intro a
    have e := range (fields tests a.val 9 a.isLt (by decide) a.isLt.ne) ht
    simpa only [dir,edge,ite_true,segment,Coeff.read] using e
  · intro a c ne
    have e := range (fields tests a.val c.val a.isLt (by omega) (fun h ↦ ne (Fin.ext h))) ht
    simpa only [dir,edge,ite_eq_right c.isLt.ne,
      signed_line,pair,pairIndex,segment,Coeff.read] using e

end Piece
end SS9.Wide
end
end
