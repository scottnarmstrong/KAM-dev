/-
Copyright (c) 2026. All rights reserved.
-/
module
public import SS9.Barrier
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-!
# Discrete propagation along a mesh

Local tests may give pointwise bounds or the stronger integral bounds.
An initial estimate in the first frame suffices, including an estimate
obtained by changing coordinates at the end of an earlier interval.
-/

@[expose] public section
noncomputable section
namespace SS9
open Set

namespace Barrier

structure Governs (b : Barrier) (p : Budget) (ε D R : ℝ) : Prop where
  valid : ∀ r ∈ Icc 0 R, (p.resize r).Admissible
  rate : ∀ r ∈ Icc 0 R, (p.resize r).meanRate ε D ≤ b.g*(r+b.d)^2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {p : Budget} {ε D T R : ℝ} {m : Mesh E} {N : ℕ} {A : E → E} {J : E → E → E}
variable {b : Barrier}

def Estimates (m : Mesh E) (A : E → E) (J : E → E → E) (p : Budget) (ε D : ℝ) (N : ℕ) : Prop :=
  (ε = p.ε ∧ D = p.D) ∨ ∀ i < N, (m.arc i).Mean A J (m.width i) ε D

theorem varying (v : m.Checked A J p N) (est : Estimates m A J p ε D N)
    (endtime : m.time N ≤ T) (fits : b.Fits T R) (rate : b.Governs p ε D R) :
    m.Varying A J (fun i ↦ p.resize (b.radius (m.time (i+1))))
      (fun i ↦ m.node (i+1)) (fun i ↦ b.radius (m.time i))
      (fun _ ↦ 1) (fun i ↦ b.charge (m.time (i+1))) N := by
  have time (i : ℕ) (hi : i < N) : m.time (i+1) ∈ Icc 0 T :=
    ⟨v.nonneg hi, (v.mono hi le_rfl).trans endtime⟩
  have step (i : ℕ) (hi : i < N) :=
    fits.step (v.increasing i hi) (time i hi).2 (v.checks i hi).duration.2
  refine ⟨v.positive,v.start,fun i hi ↦ (v.checks i hi).resize _,
    fun i hi ↦ rate.valid _ (fits.range (time i hi)), fun _ _ ↦ Vertex.Change.same _,
    fun _ _ ↦ fits.nonneg _,?_,step,?_⟩
  · intro i hi
    have pay := rate.rate _ (fits.range (time i hi))
    rcases est with ⟨rfl,rfl⟩ | prim
    · exact Or.inl pay
    · exact Or.inr ⟨ε,D,prim i hi,pay⟩
  · intro i hi
    rw [one_mul]
    exact step i hi

theorem reach_mono (cap : p.B ≥ 0) {x y : ℝ} (le : x ≤ y) :
    (p.resize x).reach ≤ (p.resize y).reach := by
  unfold Budget.reach Budget.resize
  dsimp only
  gcongr

/-- All times here are scaled. This version applies equally to a whole run
and to a subsequent interval with a new initial frame. -/
theorem continued {d : ℕ} {κ : ℝ} {c : Fin 9 → ℝ} {z : State d} {m : Mesh (Configuration d)}
    (regime : Regime d κ c)
    (v : m.Checked (newton κ c) (newtonJac κ c) p N)
    (est : Estimates m (newton κ c) (newtonJac κ c) p ε D N)
    (endtime : m.time N ≤ T) (fits : b.Fits T R) (rate : b.Governs p ε D R)
    (dist : ∀ i < N, ∀ t ∈ Icc 0 (m.width i), Distances ((m.arc i).state t).1)
    (entry : ‖(m.node 0).coeff z‖ ≤ b.a - b.d) :
    ∃ x, x 0 = z ∧ Follows (newton κ c) x 0 (m.time N) ∧
      (∀ y, y 0 = z → Follows (newton κ c) y 0 (m.time N) →
        EqOn x y (Icc 0 (m.time N))) ∧
      (∀ t ∈ Icc 0 (m.time N), Separated (x t).1) ∧
      (∀ i ≤ N, ‖(m.node i).coeff (x (m.time i))‖ ≤ b.radius (m.time i)) ∧
      ∀ i < N, ∀ t ∈ Icc 0 (m.width i),
        ‖(x (m.time i + t)).1 - ((m.arc i).state t).1‖ ≤ (p.resize R).reach := by
  have valid := varying v est endtime fits rate
  have smooth (i : ℕ) (hi : i < N) :
      (m.arc i).Regular (newton κ c) (newtonJac κ c) (m.width i) :=
    regular_of_distances regime (dist i hi)
      (fun t ht ↦ ((v.checks i hi).state_deriv t ht).continuousWithinAt)
  have init : ‖(m.node 0).coeff z‖ ≤ b.radius (m.time 0) := by
    rwa [v.start,zero]
  obtain ⟨x,hx,dx,unique,radii,_,arc⟩ := valid.tracking.confinement smooth init
  refine ⟨x,hx,dx,unique,?_,radii,?_⟩
  · intro t ht
    obtain ⟨i,hi,s,hs,rfl⟩ := Mesh.locate v.start v.increasing v.positive ht
    have away := (dist i hi s hs).separated regime.dim
      ((arc i hi s hs).trans (valid.admissible i hi).tube.le)
    rw [add_sub_cancel] at away
    exact away
  · intro i hi t ht
    have cap := (fits.range (t := m.time (i+1))
      ⟨v.nonneg hi,(v.mono hi le_rfl).trans endtime⟩).2
    exact (arc i hi t ht).trans (reach_mono (valid.admissible i hi).b cap)

end Barrier
end SS9
end
end
