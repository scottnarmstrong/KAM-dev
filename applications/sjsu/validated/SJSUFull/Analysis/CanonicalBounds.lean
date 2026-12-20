/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Analysis.CanonicalPath
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Block form of the canonical stability result, including both endpoints. -/
public section
noncomputable section
namespace SJSUAnalysis.Canonical
open Set Edge Orbital
variable {d : ℕ} {l μ a b : ℝ} {ν c : Fin 3 → ℝ} {box : Fin 3 → Band} {z₀ : State d}

@[expose] def CanonicalBounds (μ : ℝ) (ν : Fin 3 → ℝ) (box : Fin 3 → Band) (z : State d) :=
  ∀ i, Within (box i) (1+μ*ν i) (z.1 i) (speed μ ν z.2 i) ∧
    len (z.1 i) ∈ Icc (box i).peri (box i).apo

theorem Scaling.bounds (h : Scaling l μ ν c) {y : State d}
    (hy : Bounded (l^2) c box y)
    (hr : ∀ i, len (y.1 i) ∈ Icc (box i).peri (box i).apo) :
    CanonicalBounds μ ν box (toCanonical l ν c y) := by
  intro i
  refine ⟨?_,hr i⟩
  change Within _ _ (y.1 i) (speed μ ν (momentum l ν c y.2) i)
  rw [h.speed_eq,← h.masses i]
  apply scaling_within h.time _ (hy i)
  rw [h.masses i]
  exact add_pos zero_lt_one (mul_pos h.small (h.positive _))

theorem Scaling.trajectory (h : Scaling l μ ν c)
    (hab : a < b) (hi : 0 ∈ Icc a b)
    (hx : Stable (l^2) c (toPhysical l μ ν z₀) a b box) :
    ∃ z, z 0 = z₀ ∧ ∀ t ∈ Icc (l*a) (l*b), Apart (z t).1 2 1 ∧
      BlockEquation μ ν z t ∧ CanonicalBounds μ ν box (z t) := by
  obtain ⟨x,ini,dx,_,bands⟩ := hx
  obtain ⟨y,eq,dy⟩ := dx.extension hab
  refine ⟨convertPath l ν c y,?_,?_⟩
  · rw [convertPath,zero_div,eq hi,ini,h.inverse]
  · intro t ht
    have hu : t/l ∈ Icc a b :=
      ⟨(le_div_iff₀' h.time).mpr ht.1,(div_le_iff₀' h.time).mpr ht.2⟩
    refine ⟨?_,h.convert_derivative (dy _ hu),?_⟩
    · change Apart (y (t/l)).1 2 1
      rw [eq hu]
      exact (bands _ hu).1
    · rw [convertPath,eq hu]
      exact h.bounds (bands _ hu).2.1 (bands _ hu).2.2

end SJSUAnalysis.Canonical
end
