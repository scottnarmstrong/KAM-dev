/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Analysis.Glue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
From a finite list of local data to a single orbit with vertex enclosures.
Only indices up to N (strictly below N for the jets) enter the hypotheses.
-/

public section
noncomputable section
namespace SJSUAnalysis

open Set
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- End time in years of exactly k quarter-year steps. -/
@[expose] def years (k : ℕ) : ℝ := (k:ℝ) / 4

theorem years_zero : years 0 = 0 := by norm_num [years]

theorem years_succ (k : ℕ) : years (k+1) = years k + 1/4 := by
  rw [years, years, Nat.cast_add, Nat.cast_one, add_div]

theorem years_nonneg (k : ℕ) : 0 ≤ years k := div_nonneg (Nat.cast_nonneg k) (by norm_num)

theorem years_mono {k l : ℕ} (h : k ≤ l) : years k ≤ years l :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by norm_num)

/-- A finite sequence of vertex bounds, jets and scalar comparisons. -/
structure Chain (A : E → E) (N : ℕ) (v : ℕ → Vertex E) (j : ℕ → Jet E)
    (B C r : ℕ → ℝ) (ε D Q U V : ℝ) : Prop where
  control : ∀ i, i ≤ N → Controlled (v i) (B i) (C i)
  check : ∀ i, i < N → Valid (j i) A ε D Q (B i)
  join : ∀ i, i < N → Joins (j i) (v i) (v (i+1)) U V
  small : ∀ i, i < N → B i * r i ≤ 1/1000
  scalar : ∀ i, i < N → r i + delta (B i) (C (i+1)) ε D Q U V (r i) ≤ r (i+1)

namespace Chain
variable {A : E → E} {x₀ : E × E} {x y : ℝ → E × E} {N : ℕ}
variable {v : ℕ → Vertex E} {j : ℕ → Jet E} {B C r : ℕ → ℝ} {ε D Q U V : ℝ}
variable (h : Chain A N v j B C r ε D Q U V)
include h

theorem vertex (h₀ : Inside (v 0) x₀ (r 0)) {m : ℕ} (hm : m ≤ N)
    (hx : x 0 = x₀) (hx' : Follows A x 0 (years m)) :
    Inside (v m) (x (years m)) (r m) := by
  induction m with
  | zero => rw [years_zero, hx]; exact h₀
  | succ k ih =>
    have hv := ih (Nat.le_of_succ_le hm) (hx'.restrict (years_mono (Nat.le_succ k)))
    rw [years_succ] at hx' ⊢
    exact (h.check k hm).next (h.join k hm) (h.control (k+1) hm)
      (h.small k hm) (h.scalar k hm) hv (hx'.last (years_nonneg k))

private theorem smallAt {k : ℕ} (hk : k < N) (hx : Inside (v k) x₀ (r k)) :
    ‖x₀ - (j k).center 0‖ ≤ 1/1000 := by
  rw [← (h.join k hk).start]
  exact ((h.control k hk.le).enclose hx).trans (h.small k hk)

theorem existence [CompleteSpace E] (h₀ : Inside (v 0) x₀ (r 0)) {m : ℕ} (hm : m ≤ N) :
    ∃ x, x 0 = x₀ ∧ Follows A x 0 (years m) := by
  induction m with
  | zero => rw [years_zero]; exact baseCurve A x₀
  | succ k ih =>
    obtain ⟨x, hx, dx⟩ := ih (Nat.le_of_succ_le hm)
    have hv := h.vertex h₀ (Nat.le_of_succ_le hm) hx dx
    obtain ⟨z, hz⟩ := (h.check k hm).existsOrbit (h.smallAt hm hv)
    let y := fun t ↦ z (t - years k)
    have he : x (years k) = y (years k) := by simp only [y, sub_self, hz.1]
    rw [years_succ]
    exact ⟨glue (years k) x y,
      (glue_left _ _ _ (years_nonneg k)).trans hx,
      dx.glue (hz.translate (years k)) (years_nonneg k) (le_add_of_nonneg_right (by norm_num)) he⟩

theorem uniqueness (h₀ : Inside (v 0) x₀ (r 0)) {m : ℕ} (hm : m ≤ N)
    (hx : x 0 = x₀) (hx' : Follows A x 0 (years m))
    (hy : y 0 = x₀) (hy' : Follows A y 0 (years m)) : EqOn x y (Icc 0 (years m)) := by
  induction m with
  | zero =>
    rw [years_zero, Icc_self]
    intro t ht
    rw [mem_singleton_iff.mp ht, hx, hy]
  | succ k ih =>
    have step := years_mono (Nat.le_succ k)
    have hleft := ih (Nat.le_of_succ_le hm) (hx'.restrict step) (hy'.restrict step)
    have hu : x (years k) = y (years k) := hleft ⟨years_nonneg _,le_rfl⟩
    have hv := h.vertex h₀ (Nat.le_of_succ_le hm) hx (hx'.restrict step)
    rw [years_succ] at hx' hy' ⊢
    have hb := hy'.last (years_nonneg k)
    rw [← hu] at hb
    have hright := (h.check k hm).uniqueOrbit (h.smallAt hm hv) (hx'.last (years_nonneg k)) hb
    intro t ht
    rcases le_total t (years k) with l | l
    · exact hleft ⟨ht.1,l⟩
    · have hp : t - years k ∈ window :=
        ⟨sub_nonneg.mpr l, sub_le_iff_le_add'.mpr ht.2⟩
      simpa only [add_sub_cancel] using hright hp

/-- Global existence, uniqueness, all vertex enclosures and the position
bounds at every intermediate real time in every step. -/
theorem confinement [CompleteSpace E] (h₀ : Inside (v 0) x₀ (r 0)) :
    ∃ x, x 0 = x₀ ∧ Follows A x 0 (years N) ∧
      (∀ y, y 0 = x₀ → Follows A y 0 (years N) → EqOn x y (Icc 0 (years N))) ∧
      (∀ i, i ≤ N → ‖x (years i) - (v i).center‖ ≤ B i * r i) ∧
      ∀ i, i < N → ∀ t ∈ window,
        ‖(x (years i + t)).1 - ((j i).center t).1‖ ≤ ell (B i) ε (r i) := by
  obtain ⟨x, hx, dx⟩ := h.existence h₀ (le_refl N)
  have every (i : ℕ) (hi : i ≤ N) :=
    h.vertex h₀ hi hx (dx.restrict (years_mono hi))
  refine ⟨x,hx,dx,fun _ hy dy ↦ h.uniqueness h₀ le_rfl hx dx hy dy,
    fun i hi ↦ (h.control i hi).enclose (every i hi), ?_⟩
  intro i hi t ht
  obtain ⟨w, hw, hw₀⟩ := every i hi.le
  rw [(h.join i hi).start, (h.join i hi).initial] at hw₀
  have ds := dx.restrict (years_mono (show i+1 ≤ N from hi))
  rw [years_succ] at ds
  have hz := (h.check i hi).displacement (ds.last (years_nonneg i))
  rw [hw₀] at hz
  exact (h.check i hi).position hw (h.small i hi) hz ht

end Chain
end SJSUAnalysis
end
