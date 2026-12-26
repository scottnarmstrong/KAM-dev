/-
Copyright (c) 2026. All rights reserved.
-/
module
public import SS9L.SizeResult
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Carry a bound on the change of coefficients along an existing tape

An envelope bounds the vector increment on a single step by the increase
in allotted radius. The summed estimate retains the starting vector.
-/
@[expose] public section
noncomputable section
namespace SS9Wide
open SS9 SS9.Data SS9.Million SS9L.Size Set

def ceiling : ℝ := 21/10^19

theorem admissible {r : ℝ} (h : r ∈ Icc 0 ceiling) : (budget.resize r).Admissible := by
  rcases h with ⟨lo,hi⟩
  unfold ceiling at hi
  constructor <;> norm_num [Budget.resize,budget,Budget.reach,stateUnit] <;> linarith

abbrev Grav := newton (d := 3) kappa masses
abbrev Jac := newtonJac (d := 3) kappa masses

structure Envelope (r : ℝ → ℝ) (T : ℝ) : Prop where
  range : ∀ t ∈ Icc 0 T, r t ∈ Icc 0 ceiling
  step : ∀ {t h : ℝ} {a b : Join.Node} {j : Arc (Configuration 3)}
    {z : State 3} {x : ℝ → State 3},
    0 ≤ t → t+h ≤ T → j.Checked Grav Jac a b budget h → j.Regular Grav Jac h →
    ‖a.coeff z‖ ≤ r t → Solves (field Grav) z h x →
    ‖b.coeff (x h) - a.coeff z‖ ≤ r (t+h) - r t

variable {m : PathMesh} {M : ℕ} {W : Configuration 3 → Prop} {T : ℝ} {r : ℝ → ℝ}
    {z : State 3} {x : ℝ → State 3}

theorem smooth (leg : Leg m M W) (i : ℕ) (hi : i < M) :
    (m.arc i).Regular Grav Jac (m.width i) :=
  regular_of_distances parameters (leg.clear i hi)
    (fun t ht ↦ ((leg.checked.checks i hi).state_deriv t ht).continuousWithinAt)

/-- The extra premise retains the vector at the start of this particular mesh.
It permits a sharper per-column residual bound for structured data. -/
structure Sweep (m : PathMesh) (M : ℕ) (z : State 3) (r : ℝ → ℝ) : Prop where
  range : ∀ i ≤ M, r (m.time i) ≤ ceiling
  step : ∀ i < M, ∀ {y : State 3} {v : ℝ → State 3},
    ‖(m.node i).coeff y - (m.node 0).coeff z‖ ≤ r (m.time i) - r 0 →
    ‖(m.node i).coeff y‖ ≤ r (m.time i) →
    Solves (field Grav) y (m.width i) v →
    ‖(m.node (i+1)).coeff (v (m.width i)) - (m.node i).coeff y‖ ≤
      r (m.time (i+1)) - r (m.time i)

theorem Envelope.sweep (env : Envelope r T) (leg : Leg m M W)
    (fin : m.time M ≤ T) (z : State 3) : Sweep m M z r := by
  constructor
  · intro i hi
    exact (env.range _ ⟨leg.checked.nonneg hi,(leg.checked.mono hi le_rfl).trans fin⟩).2
  · intro i hi y v _ cap sol
    have inc := env.step (leg.checked.nonneg hi.le)
      (show m.time i + m.width i ≤ T by
        rw [m.next_time]
        exact (leg.checked.mono hi le_rfl).trans fin)
      (leg.checked.checks i hi) (smooth leg i hi) cap sol
    rwa [m.next_time] at inc

namespace Sweep
variable (env : Sweep m M z r) (leg : Leg m M W)
    (init : ‖(m.node 0).coeff z‖ ≤ r 0)
include env leg init

theorem drift {i : ℕ} (hi : i ≤ M) (hx : x 0 = z) (dx : Follows Grav x 0 (m.time i)) :
    ‖(m.node i).coeff (x (m.time i)) - (m.node 0).coeff z‖ ≤ r (m.time i) - r 0 := by
  induction i with
  | zero => simp [leg.checked.start,hx]
  | succ i ih =>
    have prev := ih (Nat.le_of_succ_le hi) (dx.restrict (leg.checked.increasing i hi))
    have cap : ‖(m.node i).coeff (x (m.time i))‖ ≤ r (m.time i) :=
      (norm_le_norm_sub_add _ _).trans ((add_le_add prev init).trans (sub_add_cancel _ _).le)
    have inc := env.step i hi prev cap (leg.checked.local_orbit (Nat.lt_succ_self i) hi dx)
    rw [m.next_time] at inc
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
      ((add_le_add inc prev).trans (by linarith only))

theorem confined {i : ℕ} (hi : i ≤ M) (hx : x 0 = z) (dx : Follows Grav x 0 (m.time i)) :
    ‖(m.node i).coeff (x (m.time i))‖ ≤ ceiling := by
  have cap := env.range i hi
  have gap := env.drift leg init hi hx dx
  exact (norm_le_norm_sub_add _ _).trans
    ((add_le_add gap init).trans ((sub_add_cancel _ _).le.trans cap))

theorem exists_unique {i : ℕ} (hi : i ≤ M) :
    ∃ x, x 0 = z ∧ Follows Grav x 0 (m.time i) ∧
      ∀ y, y 0 = z → Follows Grav y 0 (m.time i) → EqOn x y (Icc 0 (m.time i)) := by
  induction i with
  | zero =>
    rw [leg.checked.start]
    obtain ⟨x,hx,dx⟩ := base_curve Grav z
    refine ⟨x,hx,dx,?_⟩
    intro y hy _ t ht
    rw [Icc_self,mem_singleton_iff] at ht
    rw [ht,hx,hy]
  | succ i ih =>
    have le := Nat.le_of_succ_le hi
    obtain ⟨x,hx,dx,ux⟩ := ih le
    have cap := env.confined leg init le hx dx
    have arc := (leg.checked.checks i hi).resize ceiling
    have ad := SS9Wide.admissible (r := ceiling) ⟨by norm_num [ceiling],le_rfl⟩
    have reg := smooth leg i hi
    obtain ⟨y,hy⟩ := arc.exists_orbit ad reg cap
    have uy (w : ℝ → State 3) (ini : w 0 = x (m.time i)) (dw : Follows Grav w 0 (m.width i)) :=
      arc.unique_orbit ad reg cap hy (show Solves (field Grav) (x (m.time i)) (m.width i) w
        from ⟨ini,dw⟩)
    obtain ⟨u,hu,du,uu,_⟩ := joined (leg.checked.nonneg le)
      (sub_nonneg.mpr (leg.checked.increasing i hi)) hx dx ux hy.1 hy.2 uy
    rw [← m.next_time]
    exact ⟨u,hu,du,uu⟩

theorem cover (hx : x 0 = z) (dx : Follows Grav x 0 (m.time M)) :
    (∀ s ∈ Icc 0 (m.time M), Separated (x s).1 ∧ W (x s).1) ∧ Shadow m M x 0 := by
  have cap (i : ℕ) (hi : i ≤ M) := env.confined leg init hi hx
    (dx.restrict (leg.checked.mono hi le_rfl))
  have ad := SS9Wide.admissible (r := ceiling) ⟨by norm_num [ceiling],le_rfl⟩
  constructor
  · intro s hs
    obtain ⟨i,hi,t,ht,rfl⟩ := Mesh.locate leg.checked.start leg.checked.increasing
      leg.checked.positive hs
    have near := ((leg.checked.checks i hi).resize ceiling).reach_le ad
      (smooth leg i hi) (cap i hi.le) (leg.checked.local_orbit hi le_rfl dx) ht
    have away := (leg.clear i hi t ht).separated parameters.dim (near.trans ad.tube.le)
    rw [add_sub_cancel] at away
    exact ⟨away,leg.bands i hi t ht _ (near.trans_lt
      (by norm_num [Budget.resize,budget,Budget.reach,ceiling,stateUnit]))⟩
  · intro i hi
    rw [zero_add]
    have close := leg.checked.bounded hi.le
    have f := close.forward ((m.node i).coeff (x (m.time i)))
    rw [Vertex.reconstruct] at f
    exact f.trans_lt ((mul_le_mul_of_nonneg_left (cap i hi.le)
      Million.admissible.b).trans_lt (by norm_num [budget,ceiling]))

end Sweep
end SS9Wide
end
end
