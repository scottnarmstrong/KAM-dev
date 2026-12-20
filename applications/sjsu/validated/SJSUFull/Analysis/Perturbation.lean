/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Analysis.Bands
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
The perturbation after subtracting the two-body motion. Both the direct
and indirect contributions of the other two planets are charged.
-/
public section
noncomputable section
namespace SJSUAnalysis.Orbital
open Set Edge
variable {d : ℕ} {κ : ℝ} {c : Fin 3 → ℝ} {q v : Configuration d}

@[expose] def gm (κ : ℝ) (c : Fin 3 → ℝ) (i : Fin 3) := κ*(1+c i)

structure Physical (κ : ℝ) (c : Fin 3 → ℝ) : Prop where
  solar : κ ∈ Icc (39:ℝ) 40
  mass : ∀ i, 0 ≤ c i
  planet : ∀ i, gm κ c i ∈ Icc (39:ℝ) 40

theorem Physical.pos (h : Physical κ c) (i : Fin 3) : 0 < gm κ c i :=
  lt_of_lt_of_le (by norm_num) (h.planet i).1

@[expose] def separation (b : Fin 3 → Band) (i k : Fin 3) :=
  max ((b i).peri - (b k).apo) ((b k).peri - (b i).apo)

structure Annuli (b : Fin 3 → Band) : Prop where
  allowed : ∀ i, Allowed (b i)
  apart : ∀ i k, i ≠ k → 0 < separation b i k

@[expose] def totalPerturbation (c : Fin 3 → ℝ) (b : Fin 3 → Band) (i : Fin 3) :=
  ∑ k ∈ Finset.univ.erase i, c k * (40/(b k).peri^2 + 40/(separation b i k)^2)

theorem cancellation (κ : ℝ) (c : Fin 3 → ℝ) (q : Configuration d) (i : Fin 3) :
    perturb (gm κ c i) (q i) (newton κ c q i) =
      -(∑ k ∈ Finset.univ.erase i, c k • (gravity κ (q k) + gravity κ (q i - q k))) := by
  have he : (gm κ c i / len (q i)^3) • q i =
      gravity κ (q i) + c i • gravity κ (q i) := by
    change (κ*(1+c i) / len (q i)^3) • q i =
      (κ/len (q i)^3) • q i + c i • (κ/len (q i)^3) • q i
    rw [smul_smul,← add_smul]
    congr 1
    ring
  rw [perturb,newton,he,← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  simp only [smul_add,Finset.sum_add_distrib]
  abel

theorem gravity_length {r : ℝ} {y : Vec d} (hk : κ ∈ Icc (39:ℝ) 40)
    (hr : 0 < r) (hy : r ≤ len y) :
    len (gravity κ y) ≤ 40/r^2 := by
  have hp := hr.trans_le hy
  have hk0 : 0 ≤ κ := by linarith only [hk.1]
  change len ((κ/len y^3) • y) ≤ _
  rw [len_smul,abs_of_nonneg (by positivity)]
  calc
    _ = κ/len y^2 := by field_simp
    _ ≤ 40/len y^2 := div_le_div_of_nonneg_right hk.2 (by positivity)
    _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (pow_le_pow_left₀ hr.le hy 2)

theorem pair_distance {b : Fin 3 → Band}
    (h : ∀ k, len (q k) ∈ Icc (b k).peri (b k).apo) (i k : Fin 3) :
    separation b i k ≤ len (q i - q k) :=
  max_le ((sub_le_sub (h i).1 (h k).2).trans (len_lower _ _))
    ((sub_le_sub (h k).1 (h i).2).trans (len_lower_rev _ _))

theorem perturbation_bound {b : Fin 3 → Band}
    (hp : Physical κ c) (hb : Annuli b)
    (hq : ∀ i, 0 < len (q i)) (h : ∀ i, Guarded (b i) (gm κ c i) (q i) (v i))
    (i : Fin 3) :
    len (perturb (gm κ c i) (q i) (newton κ c q i)) ≤ totalPerturbation c b i := by
  have hr (k : Fin 3) := (h k).radii (hb.allowed k) (hp.pos k) (hq k)
  rw [cancellation,len_neg]
  apply (len_sum _ _).trans
  apply Finset.sum_le_sum
  intro k hk
  have ne := (Finset.mem_erase.mp hk).1.symm
  rw [len_smul,abs_of_nonneg (hp.mass k)]
  apply mul_le_mul_of_nonneg_left _ (hp.mass k)
  exact (triangle _ _).trans (add_le_add
    (gravity_length hp.solar (hb.allowed k).peri (hr k).1)
    (gravity_length hp.solar (hb.apart i k ne) (pair_distance hr i k)))

end SJSUAnalysis.Orbital
end
