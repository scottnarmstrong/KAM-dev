/-
Copyright (c) 2026. All rights reserved.
Uses the endpoint gluing argument of the SJSU analysis.
-/
module
public import K47.Transport
public import K47.Glue
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# A finite concatenation of arcs

The data concern only the proposed curves and vertex frames. Existence,
uniqueness and enclosure of the true orbit follow by extending a solution
through the consecutive arcs.
-/

@[expose] public section
noncomputable section
namespace K47
open Set
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- At step k use arc k between vertices k and k+1. -/
structure Mesh (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  time : ℕ → ℝ
  node : ℕ → Vertex E
  arc : ℕ → Arc E

namespace Mesh
def width (m : Mesh E) (i : ℕ) : ℝ := m.time (i+1) - m.time i

theorem next_time (m : Mesh E) (i : ℕ) : m.time i + m.width i = m.time (i+1) :=
  add_sub_cancel _ _

/-- Finite hypotheses on nominal paths and transported frames. -/
structure Checked (m : Mesh E) (A : E → E) (J : E → E → E) (p : Budget) (N : ℕ) : Prop where
  positive : 0 < N
  start : m.time 0 = 0
  checks : ∀ i < N, (m.arc i).Checked A J (m.node i) (m.node (i+1)) p (m.width i)

variable {m : Mesh E} {A : E → E} {J : E → E → E} {p : Budget} {N : ℕ}
variable {x₀ : E × E} {x y : ℝ → E × E} {ρ : ℝ}
namespace Checked
variable (c : m.Checked A J p N)
include c

theorem increasing (i : ℕ) (hi : i < N) : m.time i ≤ m.time (i+1) :=
  sub_nonneg.mp ((by norm_num : (0:ℝ) ≤ 1/8).trans (c.checks i hi).duration.1)

theorem mono {i k : ℕ} (hi : i ≤ k) (hk : k ≤ N) : m.time i ≤ m.time k := by
  induction hi with
  | refl => exact le_rfl
  | @step l _ ih => exact (ih (by omega)).trans (c.increasing l hk)

theorem nonneg {k : ℕ} (hk : k ≤ N) : 0 ≤ m.time k := by
  simpa only [c.start] using c.mono (Nat.zero_le k) hk

theorem bounded {k : ℕ} (hk : k ≤ N) : (m.node k).Bounded p := by
  cases k with
  | zero => exact (c.checks 0 c.positive).left
  | succ l => exact (c.checks l hk).right

theorem local_orbit {i k : ℕ} (hi : i < k) (hk : k ≤ N) (hx : Follows A x 0 (m.time k)) :
    Solves (field A) (x (m.time i)) (m.width i) (fun s ↦ x (m.time i + s)) := by
  apply Follows.last _ (c.nonneg (hi.le.trans hk))
  rw [m.next_time]
  exact hx.restrict (c.mono hi hk)

variable (reg : ∀ i < N, (m.arc i).Regular A J (m.width i))
variable (hp : p.Admissible)
variable (budget : p.C * (ρ + stateUnit) + m.time N * p.rate ≤ p.R)
variable (init : ‖x₀ - (m.node 0).center‖ ≤ ρ + stateUnit)
include reg hp budget init

theorem radius {k : ℕ} (hk : k ≤ N) (hx : x 0 = x₀) (dx : Follows A x 0 (m.time k)) :
    ‖(m.node k).coeff (x (m.time k))‖ ≤ p.R := by
  let e (i : ℕ) := ‖(m.node i).coeff (x (m.time i))‖
  have base : e 0 ≤ p.C * (ρ + stateUnit) := by
    dsimp only [e]
    rw [c.start,hx]
    exact ((c.bounded (Nat.zero_le N)).backward _).trans (mul_le_mul_of_nonneg_left init hp.c)
  have increase (i : ℕ) (hi : i < k) (small : e i ≤ p.R) :
      e (i+1) ≤ e i + (m.time (i+1) - m.time i) * p.rate := by
    have h := hi.trans_le hk
    have bound := (c.checks i h).advance hp (reg i h) small (c.local_orbit hi hk dx)
    rw [m.next_time] at bound
    exact bound
  have terminal := (add_le_add_right
    (mul_le_mul_of_nonneg_right (c.mono hk le_rfl) (Budget.rate_nonneg hp)) _).trans budget
  exact (Budget.accumulated hp c.start (fun i hi ↦ c.increasing i (hi.trans_le hk))
    base increase terminal k le_rfl).2

theorem existence [CompleteSpace E] {k : ℕ} (hk : k ≤ N) :
    ∃ x, x 0 = x₀ ∧ Follows A x 0 (m.time k) := by
  induction k with
  | zero => rw [c.start]; exact base_curve A x₀
  | succ i ih =>
    have step := c.increasing i hk
    have hi : i ≤ N := Nat.le_of_succ_le hk
    obtain ⟨x, hx, dx⟩ := ih hi
    have hv := c.radius reg hp budget init hi hx dx
    obtain ⟨z, hz⟩ := (c.checks i hk).exists_orbit hp (reg i hk) hv
    let y := fun t ↦ z (t - m.time i)
    have he : x (m.time i) = y (m.time i) := by simp only [y, sub_self, hz.1]
    have dy : Follows A y (m.time i) (m.time (i+1)) := by
      simpa only [m.next_time] using hz.translate (m.time i)
    exact ⟨glue (m.time i) x y, (glue_left _ _ _ (c.nonneg hi)).trans hx,
      dx.glue dy (c.nonneg hi) step he⟩

theorem uniqueness {k : ℕ} (hk : k ≤ N)
    (hx : x 0 = x₀) (dx : Follows A x 0 (m.time k))
    (hy : y 0 = x₀) (dy : Follows A y 0 (m.time k)) : EqOn x y (Icc 0 (m.time k)) := by
  induction k with
  | zero =>
    rw [c.start, Icc_self]
    intro t ht
    rw [mem_singleton_iff.mp ht, hx, hy]
  | succ i ih =>
    have step := c.increasing i hk
    have hi : i ≤ N := Nat.le_of_succ_le hk
    have eq := ih hi (dx.restrict step) (dy.restrict step)
    have same : x (m.time i) = y (m.time i) := eq ⟨c.nonneg hi, le_rfl⟩
    have hv := c.radius reg hp budget init hi hx (dx.restrict step)
    have zy := c.local_orbit (Nat.lt_succ_self i) hk dy
    rw [← same] at zy
    have last := (c.checks i hk).unique_orbit hp (reg i hk) hv
      (c.local_orbit (Nat.lt_succ_self i) hk dx) zy
    intro t ht
    rcases le_total t (m.time i) with l | l
    · exact eq ⟨ht.1,l⟩
    · have hp' : t - m.time i ∈ Icc 0 (m.width i) :=
        ⟨sub_nonneg.mpr l, sub_le_sub ht.2 le_rfl⟩
      simpa only [add_sub_cancel] using last hp'

/-- Existence and uniqueness on the given time interval. The error bound
holds at every real time along every accepted arc. -/
theorem confinement [CompleteSpace E] :
    ∃ x, x 0 = x₀ ∧ Follows A x 0 (m.time N) ∧
      (∀ y, y 0 = x₀ → Follows A y 0 (m.time N) → EqOn x y (Icc 0 (m.time N))) ∧
      (∀ i ≤ N, ‖x (m.time i) - (m.node i).center‖ ≤ p.B * p.R) ∧
      ∀ i < N, ∀ t ∈ Icc 0 (m.width i),
        ‖(x (m.time i + t)).1 - ((m.arc i).state t).1‖ ≤ p.reach := by
  obtain ⟨x, hx, dx⟩ := c.existence reg hp budget init (le_refl N)
  have every (i : ℕ) (hi : i ≤ N) :=
    c.radius reg hp budget init hi hx (dx.restrict (c.mono hi le_rfl))
  refine ⟨x,hx,dx,fun _ hy dy ↦ c.uniqueness reg hp budget init le_rfl hx dx hy dy,
    fun i hi ↦ (c.bounded hi).close hp (every i hi), ?_⟩
  intro i hi t ht
  exact (c.checks i hi).reach_le hp (reg i hi) (every i hi.le)
    (c.local_orbit hi le_rfl dx) ht

end Checked
end Mesh
end K47
end
end
