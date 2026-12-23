/-
Copyright (c) 2026. All rights reserved.
-/
module
public import SS9.Chain
public import SS9.Regular
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Collision-free motion from finite data on a mesh

All hypotheses on the mesh refer to the proposed path. The solution and the
separations along that solution are conclusions.
-/

public section
noncomputable section
namespace SS9
open Set
variable {n d N : ℕ} {κ : ℝ} {c : Fin n → ℝ} {p : Budget} {m : Mesh (Positions n d)}
variable {ρ : ℝ} {z x₀ : RelativeState n d}

theorem Mesh.locate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {l : Mesh E} (start : l.time 0 = 0)
    (steps : ∀ i < N, l.time i ≤ l.time (i+1)) (hN : 0 < N)
    {t : ℝ} (ht : t ∈ Icc 0 (l.time N)) :
    ∃ i < N, ∃ s ∈ Icc 0 (l.width i), t = l.time i + s := by
  induction N with
  | zero => exact (lt_irrefl _ hN).elim
  | succ k ih =>
    rcases le_total (l.time k) t with le | lt
    · exact ⟨k, Nat.lt_succ_self k,t-l.time k,
        ⟨sub_nonneg.mpr le, sub_le_sub ht.2 le_rfl⟩,(add_sub_cancel _ _).symm⟩
    · cases k with
      | zero =>
        have hs : 0 ≤ l.width 0 := sub_nonneg.mpr (steps 0 (by decide))
        exact ⟨0, Nat.zero_lt_succ _,0,⟨le_rfl,hs⟩,by
          rw [add_zero]; exact le_antisymm lt (by rw [start]; exact ht.1)⟩
      | succ k =>
        obtain ⟨i,hi,s,hs,eq⟩ := ih (fun i hi ↦ steps i (Nat.lt_succ_of_lt hi))
          (Nat.zero_lt_succ _) ⟨ht.1,lt⟩
        exact ⟨i,Nat.lt_succ_of_lt hi,s,hs,eq⟩

/-- A collision-free solution with componentwise error bounds at all vertices
and along every arc, in the scaled time and speed units. -/
theorem confined_orbit
    (regime : Regime d κ c)
    (valid : m.Checked (newton κ c) (newtonJac κ c) p N)
    (dist : ∀ i < N, ∀ t ∈ Icc 0 (m.width i), Distances ((m.arc i).state t).1)
    (hp : p.Admissible)
    (budget : p.C * (ρ + stateUnit) + m.time N * p.rate ≤ p.R)
    (hz : ‖z - (m.node 0).center‖ ≤ stateUnit)
    (hx₀ : ‖x₀-z‖ ≤ ρ) :
    ∃ x, x 0 = x₀ ∧ Follows (newton κ c) x 0 (m.time N) ∧
      (∀ y, y 0 = x₀ → Follows (newton κ c) y 0 (m.time N) →
        EqOn x y (Icc 0 (m.time N))) ∧
      (∀ t ∈ Icc 0 (m.time N), Separated (x t).1) ∧
      (∀ i ≤ N, ‖x (m.time i) - (m.node i).center‖ ≤ p.B * p.R) ∧
      ∀ i < N, ∀ t ∈ Icc 0 (m.width i),
        ‖(x (m.time i + t)).1 - ((m.arc i).state t).1‖ ≤ p.reach := by
  have smooth (i : ℕ) (hi : i < N) :
      (m.arc i).Regular (newton κ c) (newtonJac κ c) (m.width i) :=
    regular_of_distances regime (dist i hi)
      (fun t ht ↦ ((valid.checks i hi).state_deriv t ht).continuousWithinAt)
  have init := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hx₀ hz)
  obtain ⟨x, hx, dx, unique, nodes, arc⟩ :=
    valid.confinement smooth hp budget init
  refine ⟨x,hx,dx,unique,?_,nodes,arc⟩
  intro t ht
  obtain ⟨i,hi,s,hs,rfl⟩ := Mesh.locate valid.start valid.increasing valid.positive ht
  have small := (arc i hi s hs).trans hp.tube.le
  have away := (dist i hi s hs).separated regime.dim small
  rw [add_sub_cancel] at away
  exact away

end SS9
end
end
