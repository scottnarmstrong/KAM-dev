/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Quadratic.Meeting
public import SJSUFull.Analysis.Chain

/-!
Existence, uniqueness and estimates at every time from successive
quadratic enclosures. There is one allowance per step, including
the last step of every block.
-/

public section
noncomputable section
namespace SJSUQuadratic
open SJSUAnalysis Set
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Data for a sequence in either direction of time. -/
structure Data (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  v : ℕ → Chart E
  j : ℕ → Trial E
  B : ℕ → ℝ
  C : ℕ → ℝ
  H : ℕ → ℝ
  r : ℕ → ℝ
  R : ℕ → ℝ

namespace Data
@[expose] def dev (a : Data E) (i : ℕ) := a.B i * a.r i + a.H i * (a.r i)^2

@[expose] def position (a : Data E) (ε D L : ℝ) (i : ℕ) :=
  Trial.size (a.B i) (a.H i) D L (a.R i) + Trial.cost ε D L (a.B i) (a.H i) (a.R i)/30

structure Tests (a : Data E) (A : E → E) (N : ℕ) (ε D L U V W : ℝ) : Prop where
  control : ∀ i, i ≤ N → (a.v i).Good (a.B i) (a.C i) (a.H i)
  check : ∀ i, i < N → (a.j i).Good A ε D L (a.B i) (a.H i)
  meeting : ∀ i, i < N → Meeting (a.j i) (a.v i) (a.v (i+1)) U V W
  allowance : ∀ i, i < N → Allowance ε D L (a.B i) (a.H i) (a.C (i+1)) (a.H (i+1))
    U V W (a.r i) (a.r (i+1)) (a.R i)

namespace Tests
variable [CompleteSpace E] [FiniteDimensional ℝ E]
variable {A : E → E} {N : ℕ} {a : Data E} {ε D L U V W : ℝ}
variable {x₀ : E × E} {x y : ℝ → E × E} {m i : ℕ}
variable (h : a.Tests A N ε D L U V W)
include h

theorem vertex (h₀ : (a.v 0).Inside x₀ (a.r 0)) (hm : m ≤ N)
    (hx : x 0 = x₀) (hx' : Follows A x 0 (years m)) :
    (a.v m).Inside (x (years m)) (a.r m) := by
  induction m with
  | zero => rw [years_zero,hx]; exact h₀
  | succ k ih =>
    have hv := ih (Nat.le_of_succ_le hm) (hx'.restrict (years_mono (Nat.le_succ k)))
    rw [years_succ] at hx' ⊢
    exact (h.meeting k hm).advance (h.check k hm) (h.control (k+1) hm)
      (h.allowance k hm) hv (hx'.last (years_nonneg k))

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
theorem small (hi : i < N) (hx : (a.v i).Inside x₀ (a.r i)) :
    ‖x₀ - (a.j i).center 0‖ ≤ 1/1000 := by
  rw [← (h.meeting i hi).basic.start]
  exact ((h.control i hi.le).enclose hx).trans (h.allowance i hi).small

theorem existence (h₀ : (a.v 0).Inside x₀ (a.r 0)) (hm : m ≤ N) :
    ∃ x, x 0 = x₀ ∧ Follows A x 0 (years m) := by
  induction m with
  | zero => rw [years_zero]; exact baseCurve A x₀
  | succ k ih =>
    obtain ⟨x,hx,dx⟩ := ih (Nat.le_of_succ_le hm)
    have hv := h.vertex h₀ (Nat.le_of_succ_le hm) hx dx
    obtain ⟨z,hz⟩ := (h.check k hm).linearTest.existsOrbit (h.small hm hv)
    let y := fun t ↦ z (t - years k)
    have he : x (years k) = y (years k) := by simp only [y,sub_self,hz.1]
    rw [years_succ]
    exact ⟨glue (years k) x y,(glue_left _ _ _ (years_nonneg k)).trans hx,
      dx.glue (hz.translate (years k)) (years_nonneg k) (le_add_of_nonneg_right (by norm_num)) he⟩

theorem uniqueness (h₀ : (a.v 0).Inside x₀ (a.r 0)) (hm : m ≤ N)
    (hx : x 0 = x₀) (hx' : Follows A x 0 (years m))
    (hy : y 0 = x₀) (hy' : Follows A y 0 (years m)) : EqOn x y (Icc 0 (years m)) := by
  induction m with
  | zero =>
    rw [years_zero,Icc_self]
    intro t ht
    rw [mem_singleton_iff.mp ht,hx,hy]
  | succ k ih =>
    have step := years_mono (Nat.le_succ k)
    have hleft := ih (Nat.le_of_succ_le hm) (hx'.restrict step) (hy'.restrict step)
    have hu : x (years k) = y (years k) := hleft ⟨years_nonneg _,le_rfl⟩
    have hv := h.vertex h₀ (Nat.le_of_succ_le hm) hx (hx'.restrict step)
    rw [years_succ] at hx' hy' ⊢
    have hb := hy'.last (years_nonneg k)
    rw [← hu] at hb
    have hr := (h.check k hm).linearTest.uniqueOrbit (h.small hm hv)
      (hx'.last (years_nonneg k)) hb
    intro t ht
    rcases le_total t (years k) with l | l
    · exact hleft ⟨ht.1,l⟩
    · have hp : t - years k ∈ window :=
        ⟨sub_nonneg.mpr l,sub_le_iff_le_add'.mpr ht.2⟩
      simpa only [add_sub_cancel] using hr hp

theorem confinement (h₀ : (a.v 0).Inside x₀ (a.r 0)) :
    ∃ x, x 0 = x₀ ∧ Follows A x 0 (years N) ∧
      (∀ y, y 0 = x₀ → Follows A y 0 (years N) → EqOn x y (Icc 0 (years N))) ∧
      (∀ i, i ≤ N → ‖x (years i) - (a.v i).center‖ ≤ a.dev i) ∧
      ∀ i, i < N → ∀ t ∈ window,
        ‖(x (years i + t)).1 - ((a.j i).center t).1‖ ≤ a.position ε D L i := by
  obtain ⟨x,hx,dx⟩ := h.existence h₀ (le_refl N)
  have every (i : ℕ) (hi : i ≤ N) := h.vertex h₀ hi hx (dx.restrict (years_mono hi))
  refine ⟨x,hx,dx,fun _ hy dy ↦ h.uniqueness h₀ le_rfl hx dx hy dy,
    fun i hi ↦ (h.control i hi).enclose (every i hi),?_⟩
  intro i hi t ht
  have sm := h.small hi (every i hi.le)
  obtain ⟨w,hw,hw₀⟩ := every i hi.le
  have ds := dx.restrict (years_mono (show i+1 ≤ N from hi))
  rw [years_succ] at ds
  have hz := (h.check i hi).linearTest.displacement (ds.last (years_nonneg i))
  have start := (h.meeting i hi).atStart hw₀
  rw [start] at sm hz
  have b := h.allowance i hi
  exact (h.check i hi).position (hw.trans (b.monotone.trans b.cap)) b.size sm hz ht

end Tests
end Data
end SJSUQuadratic
end
