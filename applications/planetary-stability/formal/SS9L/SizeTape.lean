/-
Copyright (c) 2026. All rights reserved.
-/
module
public import SS9L.SizeCheck
public import SS9L.SizePath
import Mathlib.Tactic.Linarith

/-!
# Energy measurements along one part of the proof
-/
@[expose] public section
noncomputable section
namespace SS9L.Size
open SS9 SS9.Wide SS9.Coeff SS9.Bands SS9.Million SS9.ExtendedAxis Set

variable {v w : Node} {r : Tape} {n t : ℕ}

def Starts (r : Tape) (n : ℕ) := ∀ i < n, AxisRead.test (r.node i) = true

theorem Sampled.tape (h : Sampled v w n t) : ∃ r, Section v w n t r ∧ Starts r n := by
  induction h with
  | one read step =>
    obtain ⟨r,l⟩ := (Path.single step).section_exists
    refine ⟨_,l,?_⟩
    intro i hi
    rw [show i = 0 by omega,l.first]
    exact read
  | @join u v w n m t d _ _ ih jh =>
    obtain ⟨a,l,h⟩ := ih
    obtain ⟨b,k,g⟩ := jh
    refine ⟨_,l.join k,?_⟩
    intro i hi
    by_cases small : i < n
    · simpa only [append,ite_eq_left small] using h i small
    · simp only [append,ite_eq_right small]
      exact g _ (by omega)

def Shadow (m : PathMesh) (n : ℕ) (u : ℝ → State 3) (a : ℝ) :=
  ∀ i < n, ‖u (a + m.time i) - (m.node i).center‖ < 5/10^18

theorem axes (h : Section v w n t r) (starts : Starts r n)
    {u : ℝ → State 3} {s a T : ℝ}
    (ode : Follows acceleration u 0 T) (safe : ∀ s ∈ Icc 0 T, InBands (u s).1)
    (shadow : Shadow h.mesh n (rescale (1/32) u) a)
    (h₀ : 0 ≤ a) (l : a ≤ 32*s) (u₁ : 32*s ≤ a + h.mesh.time n) (stop : s ≤ T) :
    Within (u s) := by
  have inside : 32*s - a ∈ Icc 0 (h.mesh.time n) :=
    ⟨sub_nonneg.mpr l,by linarith only [u₁]⟩
  have q := h.leg.checked
  obtain ⟨i,hi,z,hz,E⟩ := Mesh.locate q.start q.increasing q.positive inside
  have close := shadow i hi
  rw [h.center_at hi.le,rescale] at close
  have width := (q.checks i hi).duration.2
  have L := q.nonneg hi.le
  intro b
  obtain ⟨c,entry⟩ := AxisRead.test_entry (starts i hi) b
  refine over_tick ode safe ?_ ?_ stop ?_ entry close
  · linarith only [h₀,L]
  · linarith only [E,hz.1]
  · linarith only [E,hz.2,width]

end SS9L.Size
end
end
