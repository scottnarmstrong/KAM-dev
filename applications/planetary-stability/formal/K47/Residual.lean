/-
Copyright (c) 2026. All rights reserved.
-/
module
public import K47.EdgeTest
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! From the rational tests for each edge to the residuals of the assembled equations. -/
@[expose] public section
noncomputable section
namespace K47.Coeff
open K47.Edge Set Polynomial

def ratios (c : Ratios) : Fin 4 → ℝ := fun i ↦ c i

def weighted (c : Ratios) (f : Orbit 3) (g : Fin 4 → Orbit 3) : Orbit 3 :=
  fun i a ↦ -f i a - (∑ j, C (c j)*f j a) - ∑ j ∈ Finset.univ.erase i, C (c j)*g i j a

theorem read_weighted (c : Ratios) (f : Orbit 3) (g : Fin 4 → Orbit 3) (t : ℝ) :
    read (weighted c f g) t = assemble (ratios c) (read f t) (fun i ↦ read (g i) t) := by
  funext i a
  simp only [read,atLine,weighted,value,map_sub,map_sum,map_neg,map_mul,aeval_C,
    assemble,Pi.sub_apply,Pi.neg_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,ratios]
  rfl

def second (q : Orbit 3) := speed (speed q)

/-- Uniform error tolerances for the two sorts of edges, the final two sums,
and the two frame norms. -/
structure Limits where
  solar : ℚ
  pair : ℚ
  js : ℚ
  jp : ℚ
  acc : ℚ
  tangent : ℚ
  B : ℚ
  inv : ℚ

structure Limits.Valid (l : Limits) (p : Budget) : Prop where
  ns : 0 ≤ l.solar
  np : 0 ≤ l.pair
  ds : 40*l.solar ≤ l.js
  dp : 40*l.pair ≤ l.jp
  ae : 0 ≤ l.acc
  te : 0 ≤ l.tangent
  forward : (l.B:ℝ) = p.B
  backward : (l.inv:ℝ) = p.C
  nominal : 6800/5000*(l.solar:ℝ) + 1800/5000*l.pair + l.acc ≤ p.ε
  variation : 24*(6800/5000*(3*(l.js:ℝ)*8) + 1800/5000*(3*l.jp*16) + l.tangent) ≤ p.D

structure Segment where
  q : Orbit 3
  y : Plan 3
  solar : Fin 4 → Tidal
  pair : Fin 4 → Fin 4 → Tidal

def Segment.force (s : Segment) (c : Ratios) : Orbit 3 :=
  weighted c (fun i ↦ direct (s.solar i) (s.q i))
    (fun i j ↦ direct (s.pair i j) (s.q i - s.q j))

def Segment.tide (s : Segment) (c : Ratios) (u : Orbit 3) : Orbit 3 :=
  weighted c (fun i ↦ action (s.solar i) (u i))
    (fun i j ↦ action (s.pair i j) (u i - u j))

structure ResidualTest (s : Segment) (h m : ℚ) (c : Ratios) (l : Limits) : Prop where
  solar : ∀ i, EdgeTest (s.q i) (s.solar i) h m (92/1000) l.solar l.js
  pair : ∀ i j, i ≠ j → EdgeTest (s.q i - s.q j) (s.pair i j) h m (2630/10000) l.pair l.jp
  variation : ∀ k i a, size h (s.y k i a) ≤ 8
  nominal : ∀ i a, size h (s.force c i a - second s.q i a) ≤ l.acc
  tangent : ∀ k i a, size h (s.tide c (s.y k) i a - second (s.y k) i a) ≤ l.tangent

variable {s : Segment} {h m : ℚ} {c : Ratios} {l : Limits} {t : ℝ} {p : Budget}

theorem diff_size {x y : Orbit 3} {r : ℚ} (hr : 0 ≤ r)
    (ht : t ∈ Icc 0 (h:ℝ)) (test : ∀ i a, size h (x i a - y i a) ≤ r) :
    ‖read x t - read y t‖ ≤ (r:ℝ) := by
  apply config_bound (by exact_mod_cast hr : 0 ≤ (r:ℝ))
  intro i a
  have b := (size_bound _ ht).trans ((Rat.cast_le (K := ℝ)).mpr (test i a))
  simpa only [read,atLine,Pi.sub_apply,value,map_sub] using b

namespace ResidualTest
variable (r : ResidualTest s h m c l) (ht : t ∈ Icc 0 (h:ℝ))
include r ht

theorem distances : Distances (read s.q t) := by
  constructor
  · intro i
    simpa [read] using (r.solar i).separation ht
  · intro i j hij
    have H := (r.pair i j hij).separation ht
    rw [signed_line] at H
    simpa [read] using H

theorem column_size (k : Label 3) : ‖read (s.y k) t‖ ≤ 8 := by
  apply config_bound (by norm_num)
  intro i a
  simpa [read,atLine] using (size_bound _ ht).trans ((Rat.cast_le (K := ℝ)).mpr (r.variation k i a))

variable (hm : 0 < m) (mass : MassBound (ratios c)) (v : l.Valid p)
include hm mass v

theorem nominal_error :
    ‖newton m (ratios c) (read s.q t) - read (second s.q) t‖ ≤ p.ε := by
  have E := diff_size v.ae ht r.nominal
  apply (norm_sub_le_norm_sub_add_norm_sub _ (read (s.force c) t) _).trans
  refine le_trans (add_le_add ?_ E) v.nominal
  rw [newton_def,Segment.force,read_weighted,assemble_sub]
  apply assemble_norm mass (Rat.cast_nonneg.mpr v.ns) (Rat.cast_nonneg.mpr v.np)
  · intro i
    exact (r.solar i).force ht (by norm_num) hm v.ns
  · intro i j ne
    have z := (r.pair i j ne).force ht (by norm_num) hm v.np
    rw [signed_line] at z
    exact z

theorem tangent_error (k : Label 3) :
    ‖newtonJac m (ratios c) (read s.q t) (read (s.y k) t) - read (second (s.y k)) t‖ ≤
      6800/5000*(3*(l.js:ℝ)*8) + 1800/5000*(3*l.jp*16) + l.tangent := by
  have E := diff_size v.te ht (r.tangent k)
  apply (norm_sub_le_norm_sub_add_norm_sub _ (read (s.tide c (s.y k)) t) _).trans
  apply add_le_add _ E
  rw [newtonJac,Segment.tide,read_weighted,assemble_sub]
  have js : 0 ≤ (l.js:ℝ) :=
    (Rat.cast_nonneg).mpr ((mul_nonneg (by norm_num) v.ns).trans v.ds)
  have jp : 0 ≤ (l.jp:ℝ) :=
    (Rat.cast_nonneg).mpr ((mul_nonneg (by norm_num) v.np).trans v.dp)
  apply assemble_norm mass (by positivity) (by positivity)
  · intro i
    exact ((r.solar i).jacobian ht (by norm_num) hm v.ns v.ds (s.y k i)).trans
      (mul_le_mul_of_nonneg_left ((norm_le_pi_norm _ i).trans (r.column_size ht k)) (by positivity))
  · intro i j ne
    have z := (r.pair i j ne).jacobian ht (by norm_num) hm v.np v.dp (s.y k i - s.y k j)
    rw [signed_line,signed_line] at z
    have u := (pair_norm (read (s.y k) t) i j).trans
      (mul_le_mul_of_nonneg_left (r.column_size ht k) (by norm_num : (0:ℝ) ≤ 2))
    exact z.trans (mul_le_mul_of_nonneg_left (u.trans_eq (by norm_num)) (by positivity))

end ResidualTest
end K47.Coeff
end
end
