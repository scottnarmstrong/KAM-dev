/-
Copyright (c) 2026. All rights reserved.
-/
module
public import SS9.Dynamics
public import SS9.Frame
public import SS9.Primitive
import Mathlib.Tactic.NormNum

/-!
# Mesh estimates with changes of basis

The position and velocity at a join remain fixed. The variation matrix can
change. A step uses pointwise residuals or bounds on their primitives.
Each arc has its own bounds and endpoint radii, so the cost of a long
continuation need not be paid on its initial segment.
-/

@[expose] public section
noncomputable section
namespace SS9
open Set
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- At the end of one step, compare the coefficients in the next frame to
the incoming coefficients. The bound is required for every state. -/
structure Vertex.Change (v w : Vertex E) (k : ℝ) : Prop where
  center : v.center = w.center
  nonneg : 0 ≤ k
  bound : ∀ x, ‖w.coeff x‖ ≤ k * ‖v.coeff x‖

theorem Vertex.Change.same (v : Vertex E) : v.Change v 1 :=
  ⟨rfl, zero_le_one, by simp⟩

theorem Vertex.Change.of_residual {v w : Vertex E} {P : (E × E) →ₗ[ℝ] (E × E)}
    {c d k : ℝ} (hs : v.center = w.center)
    (test : InverseCheck w.frame.toLinearMap P d)
    (prod : ∀ u, ‖P (v.frame u)‖ ≤ c * ‖u‖) (hk : 0 ≤ k) (h : c / (1-d) ≤ k) :
    v.Change w k :=
  ⟨hs, hk, fun x ↦ (v.change_bound w hs test prod x).trans
    (mul_le_mul_of_nonneg_right h (norm_nonneg _))⟩

namespace Mesh

/-- At the left use the original node. At the right use the exit vertex,
followed by a coordinate change to the next node. -/
structure Tracking (m : Mesh E) (A : E → E) (J : E → E → E)
    (p : ℕ → Budget) (exit : ℕ → Vertex E) (r cost : ℕ → ℝ)
      (S : ℕ → E × E → Prop) (N : ℕ) : Prop where
  positive : 0 < N
  start : m.time 0 = 0
  checks : ∀ i < N, (m.arc i).Checked A J (m.node i) (exit i) (p i) (m.width i)
  admissible : ∀ i < N, (p i).Admissible
  center : ∀ i < N, (exit i).center = (m.node (i+1)).center
  nonneg : ∀ i < N, 0 ≤ cost i
  allowed : ∀ i < N, (p i).rate ≤ cost i ∨
    ∃ ε D, (m.arc i).Mean A J (m.width i) ε D ∧ (p i).meanRate ε D ≤ cost i
  room : ∀ i < N, r i + m.width i * cost i ≤ (p i).R
  small : ∀ i ≤ N, ∀ w, S i w → ‖w‖ ≤ r i
  next : ∀ i < N, ∀ w x, S i w → ‖(exit i).coeff x - w‖ ≤ m.width i * cost i →
    S (i+1) ((m.node (i+1)).coeff x)

namespace Tracking
variable {m : Mesh E} {A : E → E} {J : E → E → E}
variable {p : ℕ → Budget} {exit : ℕ → Vertex E} {r cost : ℕ → ℝ} {S : ℕ → E × E → Prop} {N : ℕ}
variable {x₀ : E × E} {x y : ℝ → E × E}
variable (c : m.Tracking A J p exit r cost S N)
include c

theorem increasing (i : ℕ) (hi : i < N) : m.time i ≤ m.time (i+1) :=
  sub_nonneg.mp ((by norm_num : (0:ℝ) ≤ 1/8).trans (c.checks i hi).duration.1)

theorem mono {i j : ℕ} (hi : i ≤ j) (hj : j ≤ N) : m.time i ≤ m.time j := by
  induction hi with
  | refl => exact le_rfl
  | @step l _ ih => exact (ih (by omega)).trans (c.increasing l hj)

theorem time_nonneg {i : ℕ} (hi : i ≤ N) : 0 ≤ m.time i := by
  simpa only [c.start] using c.mono (Nat.zero_le i) hi

theorem cap (i : ℕ) (hi : i < N) : r i ≤ (p i).R :=
  (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr (c.increasing i hi))
    (c.nonneg i hi))).trans (c.room i hi)

theorem local_orbit {i j : ℕ} (hi : i < j) (hj : j ≤ N) (hx : Follows A x 0 (m.time j)) :
    Solves (field A) (x (m.time i)) (m.width i) (fun s ↦ x (m.time i + s)) := by
  apply Follows.last _ (c.time_nonneg (hi.le.trans hj))
  rw [m.next_time]
  exact hx.restrict (c.mono hi hj)

variable (reg : ∀ i < N, (m.arc i).Regular A J (m.width i))
include reg

theorem increment {i : ℕ} (hi : i < N) (dx : Follows A x 0 (m.time (i+1)))
    (small : ‖(m.node i).coeff (x (m.time i))‖ ≤ r i) :
    ‖(exit i).coeff (x (m.time (i+1))) - (m.node i).coeff (x (m.time i))‖ ≤
      m.width i * cost i := by
  have hv := small.trans (c.cap i hi)
  have curve := c.local_orbit (Nat.lt_succ_self i) hi dx
  have pos : 0 ≤ m.width i := sub_nonneg.mpr (c.increasing i hi)
  rcases c.allowed i hi with a | ⟨ε,D,h,a⟩
  · have b := (c.checks i hi).increment (c.admissible i hi) (reg i hi) hv curve
    rw [m.next_time] at b
    exact b.trans (mul_le_mul_of_nonneg_left a pos)
  · have b := (c.checks i hi).increment_mean (c.admissible i hi) (reg i hi) h hv curve
    rw [m.next_time] at b
    exact b.trans (mul_le_mul_of_nonneg_left a pos)

variable (init : S 0 ((m.node 0).coeff x₀))
include init

theorem member {j : ℕ} (hj : j ≤ N) (hx : x 0 = x₀) (dx : Follows A x 0 (m.time j)) :
    S j ((m.node j).coeff (x (m.time j))) := by
  induction j with
  | zero => rw [c.start, hx]; exact init
  | succ i ih =>
    have prev := ih (Nat.le_of_succ_le hj) (dx.restrict (c.increasing i hj))
    exact c.next i hj _ _ prev (c.increment reg hj dx (c.small i (Nat.le_of_succ_le hj) _ prev))

theorem radius {j : ℕ} (hj : j ≤ N) (hx : x 0 = x₀) (dx : Follows A x 0 (m.time j)) :
    ‖(m.node j).coeff (x (m.time j))‖ ≤ r j :=
  c.small j hj _ (c.member reg init hj hx dx)

theorem existence [CompleteSpace E] {j : ℕ} (hj : j ≤ N) :
    ∃ x, x 0 = x₀ ∧ Follows A x 0 (m.time j) := by
  induction j with
  | zero => rw [c.start]; exact base_curve A x₀
  | succ i ih =>
    have step := c.increasing i hj
    have hi : i ≤ N := Nat.le_of_succ_le hj
    obtain ⟨x, hx, dx⟩ := ih hi
    have hv := (c.radius reg init hi hx dx).trans (c.cap i hj)
    obtain ⟨z, hz⟩ := (c.checks i hj).exists_orbit (c.admissible i hj) (reg i hj) hv
    let y := fun t ↦ z (t - m.time i)
    have he : x (m.time i) = y (m.time i) := by simp only [y, sub_self, hz.1]
    have dy : Follows A y (m.time i) (m.time (i+1)) := by
      simpa only [m.next_time] using hz.translate (m.time i)
    exact ⟨glue (m.time i) x y, (glue_left _ _ _ (c.time_nonneg hi)).trans hx,
      dx.glue dy (c.time_nonneg hi) step he⟩

theorem uniqueness {j : ℕ} (hj : j ≤ N)
    (hx : x 0 = x₀) (dx : Follows A x 0 (m.time j))
    (hy : y 0 = x₀) (dy : Follows A y 0 (m.time j)) : EqOn x y (Icc 0 (m.time j)) := by
  induction j with
  | zero =>
    rw [c.start, Icc_self]
    intro t ht
    rw [mem_singleton_iff.mp ht, hx, hy]
  | succ i ih =>
    have step := c.increasing i hj
    have hi : i ≤ N := Nat.le_of_succ_le hj
    have eq := ih hi (dx.restrict step) (dy.restrict step)
    have same : x (m.time i) = y (m.time i) := eq ⟨c.time_nonneg hi, le_rfl⟩
    have hv := (c.radius reg init hi hx (dx.restrict step)).trans (c.cap i hj)
    have zy := c.local_orbit (Nat.lt_succ_self i) hj dy
    rw [← same] at zy
    have last := (c.checks i hj).unique_orbit (c.admissible i hj) (reg i hj) hv
      (c.local_orbit (Nat.lt_succ_self i) hj dx) zy
    intro t ht
    rcases le_total t (m.time i) with l | l
    · exact eq ⟨ht.1,l⟩
    · have h' : t - m.time i ∈ Icc 0 (m.width i) :=
        ⟨sub_nonneg.mpr l, sub_le_sub ht.2 le_rfl⟩
      simpa only [add_sub_cancel] using last h'

theorem confinement [CompleteSpace E] :
    ∃ x, x 0 = x₀ ∧ Follows A x 0 (m.time N) ∧
      (∀ y, y 0 = x₀ → Follows A y 0 (m.time N) → EqOn x y (Icc 0 (m.time N))) ∧
      (∀ i ≤ N, ‖(m.node i).coeff (x (m.time i))‖ ≤ r i) ∧
      (∀ i < N, ‖x (m.time (i+1)) - (m.node (i+1)).center‖ ≤ (p i).B * (p i).R) ∧
      ∀ i < N, ∀ t ∈ Icc 0 (m.width i),
        ‖(x (m.time i + t)).1 - ((m.arc i).state t).1‖ ≤ (p i).reach := by
  obtain ⟨x,hx,dx⟩ := c.existence reg init (le_refl N)
  have every (i : ℕ) (hi : i ≤ N) :=
    c.radius reg init hi hx (dx.restrict (c.mono hi le_rfl))
  refine ⟨x,hx,dx,fun _ hy dy ↦ c.uniqueness reg init le_rfl hx dx hy dy, every, ?_, ?_⟩
  · intro i hi
    rw [← c.center i hi]
    have bound := c.increment reg hi (dx.restrict (c.mono hi le_rfl)) (every i hi.le)
    apply (c.checks i hi).right.close (c.admissible i hi)
    apply le_trans _ (c.room i hi)
    rw [add_comm (r i)]
    exact (norm_le_norm_sub_add _ _).trans (add_le_add bound (every i hi.le))
  · intro i hi t ht
    exact (c.checks i hi).reach_le (c.admissible i hi) (reg i hi)
      ((every i hi.le).trans (c.cap i hi)) (c.local_orbit hi le_rfl dx) ht

end Tracking

/-- Specialize to balls about zero in moving coordinates. -/
structure Varying (m : Mesh E) (A : E → E) (J : E → E → E)
    (p : ℕ → Budget) (exit : ℕ → Vertex E) (r k cost : ℕ → ℝ) (N : ℕ) : Prop where
  positive : 0 < N
  start : m.time 0 = 0
  checks : ∀ i < N, (m.arc i).Checked A J (m.node i) (exit i) (p i) (m.width i)
  admissible : ∀ i < N, (p i).Admissible
  change : ∀ i < N, (exit i).Change (m.node (i+1)) (k i)
  nonneg : ∀ i < N, 0 ≤ cost i
  allowed : ∀ i < N, (p i).rate ≤ cost i ∨
    ∃ ε D, (m.arc i).Mean A J (m.width i) ε D ∧ (p i).meanRate ε D ≤ cost i
  room : ∀ i < N, r i + m.width i * cost i ≤ (p i).R
  next : ∀ i < N, k i * (r i + m.width i * cost i) ≤ r (i+1)

theorem Varying.tracking {m : Mesh E} {A : E → E} {J : E → E → E}
    {p : ℕ → Budget} {exit : ℕ → Vertex E} {r k cost : ℕ → ℝ} {N : ℕ}
    (c : m.Varying A J p exit r k cost N) :
    m.Tracking A J p exit r cost (fun i w ↦ ‖w‖ ≤ r i) N := by
  refine ⟨c.positive, c.start, c.checks, c.admissible, fun i hi ↦ (c.change i hi).center,
    c.nonneg, c.allowed, c.room, fun _ _ _ h ↦ h, ?_⟩
  intro i hi w x hw hx
  have bound : ‖(exit i).coeff x‖ ≤ r i + m.width i * cost i := by
    rw [add_comm (r i)]
    exact (norm_le_norm_sub_add _ w).trans (add_le_add hx hw)
  exact ((c.change i hi).bound x).trans
    ((mul_le_mul_of_nonneg_left bound (c.change i hi).nonneg).trans (c.next i hi))

end Mesh

/-- Newtonian confinement with a variable sequence of residual
bounds and possible changes of the basis after any accepted step. -/
theorem continued_orbit {d N : ℕ} {κ : ℝ} {c : Fin 9 → ℝ}
    {p : ℕ → Budget} {m : Mesh (Configuration d)} {exit : ℕ → Vertex (Configuration d)}
    {r k cost : ℕ → ℝ} {ρ : ℝ} {z x₀ : State d} (regime : Regime d κ c)
    (valid : m.Varying (newton κ c) (newtonJac κ c) p exit r k cost N)
    (dist : ∀ i < N, ∀ t ∈ Icc 0 (m.width i), Distances ((m.arc i).state t).1)
    (start : (p 0).C * (ρ + stateUnit) ≤ r 0)
    (hz : ‖z - (m.node 0).center‖ ≤ stateUnit) (hx₀ : ‖x₀-z‖ ≤ ρ) :
    ∃ x, x 0 = x₀ ∧ Follows (newton κ c) x 0 (m.time N) ∧
      (∀ y, y 0 = x₀ → Follows (newton κ c) y 0 (m.time N) →
        EqOn x y (Icc 0 (m.time N))) ∧
      (∀ t ∈ Icc 0 (m.time N), Separated (x t).1) ∧
      (∀ i ≤ N, ‖(m.node i).coeff (x (m.time i))‖ ≤ r i) ∧
      ∀ i < N, ∀ t ∈ Icc 0 (m.width i),
        ‖(x (m.time i + t)).1 - ((m.arc i).state t).1‖ ≤ (p i).reach := by
  have smooth (i : ℕ) (hi : i < N) :
      (m.arc i).Regular (newton κ c) (newtonJac κ c) (m.width i) :=
    regular_of_distances regime (dist i hi)
      (fun t ht ↦ ((valid.checks i hi).state_deriv t ht).continuousWithinAt)
  have h := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hx₀ hz)
  have init : ‖(m.node 0).coeff x₀‖ ≤ r 0 :=
    ((valid.checks 0 valid.positive).left.backward _).trans
      ((mul_le_mul_of_nonneg_left h (valid.admissible 0 valid.positive).c).trans start)
  obtain ⟨x, hx, dx, unique, radii, _, arc⟩ := valid.tracking.confinement smooth init
  refine ⟨x,hx,dx,unique,?_,radii,arc⟩
  intro t ht
  obtain ⟨i,hi,s,hs,rfl⟩ := Mesh.locate valid.start valid.tracking.increasing valid.positive ht
  have away := (dist i hi s hs).separated regime.dim
    ((arc i hi s hs).trans (valid.admissible i hi).tube.le)
  rw [add_sub_cancel] at away
  exact away

end SS9
end
end
