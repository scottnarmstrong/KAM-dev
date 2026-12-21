/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Shift.Enclosed
import Mathlib.Tactic.Ring

/-!
Windows are centered on the true trajectory, with velocities in physical
time. The stability conclusion for each new initial condition includes
existence, uniqueness, separation and the continuous element bounds.
-/

public section
noncomputable section
namespace SJSUShift
open Set SJSUAnalysis SJSUAnalysis.Orbital
variable {d T n k : ℕ} {ρ ε D U V κ t : ℝ} {c : Fin 3 → ℝ}
variable {v : ℕ → Vertex (Configuration d)} {j : ℕ → Jet (Configuration d)}
variable {y z : State d} {box : Fin 3 → Band} {marg : Fin 3 → Margins}

theorem flip_stable (h : Stable κ c (flip y) (-t) t box) :
    Stable κ c y (-t) t box := by
  obtain ⟨x,ini,dx,uniq,cond⟩ := h
  have move (u : ℝ) (hu : u ∈ Icc (-t) t) : -u ∈ Icc (-t) t :=
    ⟨neg_le_neg hu.2,neg_le.mp hu.1⟩
  refine ⟨fun u ↦ flip (x (-u)),by simp only [neg_zero,ini,SJSUAnalysis.flip_flip],
    by simpa only [neg_neg] using dx.reverse,?_,?_⟩
  · intro p hp dp u hu
    have corr : Follows (newton κ c) (fun u ↦ flip (p (-u))) (-t) t := by
      simpa only [neg_neg] using dp.reverse
    have eq := uniq _ (by simp only [neg_zero,hp]) corr (move u hu)
    change flip (x (-u)) = p u
    rw [eq,neg_neg,SJSUAnalysis.flip_flip]
  · intro u hu
    obtain ⟨a,b,r⟩ := cond _ (move _ hu)
    exact ⟨a,b.flip,r⟩

@[expose] def Patches (κ : ℝ) (c : Fin 3 → ℝ) (z : State d)
    (T n : ℕ) (ρ : ℝ) (box : Fin 3 → Band) :=
  ∀ x : ℝ → State d, x 0 = z → Follows (newton κ c) x 0 (years (4*T)) →
    ∀ k, Interior T n k → ∀ y, ‖y - x (years k)‖ ≤ ρ →
      Stable κ c y (-(years n)) (years n) box

@[expose] def Windows (κ : ℝ) (c : Fin 3 → ℝ) (z : State d)
    (T n : ℕ) (ρ : ℝ) (box : Fin 3 → Band) :=
  ∃ x : ℝ → State d, x 0 = z ∧ Follows (newton κ c) x (-(T:ℝ)) T ∧
    (∀ y, y 0 = z → Follows (newton κ c) y (-(T:ℝ)) T → EqOn x y (Icc (-(T:ℝ)) T)) ∧
    (∀ u ∈ Icc (-(T:ℝ)) T, Bounded κ c box (x u)) ∧
    ∀ k, Interior T n k → ∀ y,
      (‖y - x (years k)‖ ≤ ρ ∨ ‖y - x (-(years k))‖ ≤ ρ) →
        Stable κ c y (-(years n)) (years n) box

theorem windows (core : Stable κ c z (-(T:ℝ)) T box)
    (p : Patches κ c z T n ρ box) (q : Patches κ c (flip z) T n ρ box) :
    Windows κ c z T n ρ box := by
  obtain ⟨x,ini,dx,uniq,hc⟩ := core
  refine ⟨x,ini,dx,uniq,fun u hu ↦ (hc u hu).2.1,?_⟩
  have pos : 0 ≤ (T:ℝ) := Nat.cast_nonneg _
  have eq : years (4*T) = T := by unfold years; push_cast; ring
  intro i hi y hy
  rcases hy with hy|hy
  · exact p x ini (by rw [eq]; exact dx.right (neg_nonpos.mpr pos)) i hi y hy
  · apply flip_stable
    apply q (fun u ↦ flip (x (-u))) (by simp only [neg_zero,ini])
      (by rw [eq]; exact (dx.restrict pos).reverseToZero) i hi
    rw [flip_dist]
    exact hy

end SJSUShift
end
