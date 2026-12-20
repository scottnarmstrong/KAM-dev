/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Analysis.FirstExit
public import SJSUFull.Analysis.Applications
import Mathlib.Tactic.Linarith

/-! From two-sided vertex estimates to continuous osculating-element bounds. -/
public section
noncomputable section
namespace SJSUAnalysis.Orbital
open Set Edge
variable {d N : ℕ} {a b κ s t : ℝ} {c : Fin 3 → ℝ} {x : ℝ → State d} {m : Fin 3 → Margins}
variable {v v' : ℕ → Vertex (Configuration d)} {box : Fin 3 → Band} {x₀ y : State d}

theorem Bounded.flip (h : Bounded κ c box y) : Bounded κ c box (SJSUAnalysis.flip y) := by
  intro i
  have hh := h i
  constructor
  · simp only [SJSUAnalysis.flip,Pi.neg_apply,alpha_symm]
    exact hh.pos
  · simp only [SJSUAnalysis.flip,Pi.neg_apply,axis,alpha_symm]
    exact hh.axis
  · simp only [SJSUAnalysis.flip,Pi.neg_apply,ecc_symm]
    exact hh.ecc

theorem Bounded.radii (h : Bounded κ c box y)
    (hb : ∀ i, Allowed (box i)) (hp : Physical κ c) (hy : Apart y.1 2 1) (i : Fin 3) :
    len (y.1 i) ∈ Icc (box i).peri (box i).apo :=
  ((h i).guarded (hb i)).radii (hb i) (hp.pos i)
    (lt_of_lt_of_le (by norm_num) ((hy.1 i).trans (norm_le_len _)))

theorem Motion.positiveTime (h : Motion κ c x 0 (years N)) (hN : 0 < N)
    (hm : Sufficient c m) (hv : ∀ i, i ≤ N → Bounded κ c (nodes m) (x (years i))) :
    ∀ t ∈ Icc 0 (years N), Bounded κ c (results m) (x t) := by
  intro t ht
  obtain ⟨i,k,s,hs,rfl⟩ := locate hN ht
  have hstep := h.restrict (years_nonneg i) (years_mono (show i+1 ≤ N from k))
  apply hstep.interval hm (hv i k.le) (hv _ k)
  · rw [years_succ,add_sub_cancel_left]
  · rw [years_succ]
    exact ⟨le_add_of_nonneg_right hs.1,add_le_add_right hs.2 _⟩

/-- The guarded neighborhood is in the unflipped coordinates of the
forward-time numerical data for each pass. -/
@[expose] def AtVertices (κ : ℝ) (c : Fin 3 → ℝ) (box : Fin 3 → Band) (N : ℕ)
    (v : ℕ → Vertex (Configuration d)) : Prop :=
  ∀ i, i ≤ N → ∀ y, ‖y - (v i).center‖ ≤ 1/10^12 → Bounded κ c box y

/-- Existence, uniqueness, separation and the physical observables. -/
@[expose] def Stable (κ : ℝ) (c : Fin 3 → ℝ) (x₀ : State d) (a b : ℝ) (box : Fin 3 → Band) :=
  ∃ x, x 0 = x₀ ∧ Follows (newton κ c) x a b ∧
    (∀ y, y 0 = x₀ → Follows (newton κ c) y a b → EqOn x y (Icc a b)) ∧
    ∀ t ∈ Icc a b, Apart (x t).1 2 1 ∧ Bounded κ c box (x t) ∧
      ∀ i, len ((x t).1 i) ∈ Icc (box i).peri (box i).apo

theorem positive_stable (h : ForwardEnclosed κ c x₀ (years N) N v)
    (hN : 0 < N) (hp : Physical κ c) (hm : Sufficient c m) (hb : ∀ i, Allowed (results m i))
    (hv : AtVertices κ c (nodes m) N v) :
    Stable κ c x₀ 0 (years N) (results m) := by
  obtain ⟨x,ini,dx,uniq,apart,hx⟩ := h
  have path := motion_of_apart hp dx apart
  have all := path.positiveTime hN hm fun i hi ↦ hv i hi _ (hx i hi)
  exact ⟨x,ini,dx,uniq,fun t ht ↦
    ⟨apart t ht, all t ht, (all t ht).radii hb hp (apart t ht)⟩⟩

theorem stable (h : Enclosed κ c x₀ (years N) N v v')
    (hN : 0 < N) (hp : Physical κ c) (hm : Sufficient c m) (hb : ∀ i, Allowed (results m i))
    (hv : AtVertices κ c (nodes m) N v) (hw : AtVertices κ c (nodes m) N v') :
    Stable κ c x₀ (-(years N)) (years N) (results m) := by
  obtain ⟨x,ini,dx,uniq,apart,hx⟩ := h
  have path := motion_of_apart hp dx apart
  have hpos := years_nonneg N
  have hr := path.restrict (neg_nonpos.mpr hpos) le_rfl
  have hl : Motion κ c (fun t ↦ flip (x (-t))) 0 (years N) :=
    ⟨hp,(dx.restrict hpos).reverseToZero,fun t ht ↦ path.positive _ ⟨neg_le_neg ht.2,
      le_trans (neg_nonpos.mpr ht.1) hpos⟩⟩
  have right := hr.positiveTime hN hm fun i hi ↦ hv i hi _ (hx i hi).1
  have left := hl.positiveTime hN hm fun i hi ↦ hw i hi _ (by
    rw [← flip_flip (v' i).center, flip_dist]
    exact (hx i hi).2)
  refine ⟨x,ini,dx,uniq,fun t ht ↦ ⟨apart _ ht,?_⟩⟩
  suffices Bounded κ c (results m) (x t) from ⟨this,this.radii hb hp (apart _ ht)⟩
  rcases le_total 0 t with l|l
  · exact right t ⟨l,ht.2⟩
  · have hh := (left (-t) ⟨neg_nonneg.mpr l,neg_le.mpr ht.1⟩).flip
    simpa only [flip_flip,neg_neg] using hh

end SJSUAnalysis.Orbital
end
