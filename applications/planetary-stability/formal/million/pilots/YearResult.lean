/-
Copyright (c) 2026. All rights reserved.
-/
module
public import YearPaths
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# A radial census on a certified ten-body path

Each arithmetic path is linked to its annual rows. The number of
crossings is the cardinality of a finite set of real times on the
unique solution. Every zero has nonzero derivative.
-/
@[expose] public section
noncomputable section
namespace SS9L.Census
open SS9 SS9.Bands SS9.Edge SS9.Data SS9.Barycentric SS9.ExtendedAxis
open SS9.Wide (Node)
open SS9L.Size Two Set
open Recorded (Table stack)

def Outcome (x₀ : State 3) (Y c : ℕ) : Prop :=
  Detailed x₀ Y ∧
  ∀ x : ℝ → Phase 9 3, x 0 = embed masses x₀ →
    Follows (absolute (32^2*kappa) masses) x 0 Y →
    Count (radial (fun t ↦ observe (x t))) (radialSpeed (fun t ↦ observe (x t))) 0 Y c

variable {r s : Table} {m n c : ℕ} {a b d e : Node} {x₀ : State 3}

theorem extract (v : Verified r 0 m c) (solution : Detailed x₀ m)
    (match_all : ∀ u : ℝ → State 3, u 0 = x₀ → Follows acceleration u 0 m →
      ∀ i : ℕ, i ≤ m → Matches (observation (r i)) (radial u i) (radialSpeed u i)) :
    Outcome x₀ m c := by
  refine ⟨solution,?_⟩
  intro x ini ode
  obtain ⟨_,_,_,unique,safe⟩ := solution
  let path := fun t ↦ observe (x t)
  have rel : Follows acceleration path 0 m :=
    map_orbit (relativeMap 3) (relative_law _ _) ode
  have start : path 0 = x₀ := by simp only [path,ini,observe_embed]
  have ok (t : ℝ) (ht : t ∈ Icc (0:ℝ) m) :
      InBands (path t).1 ∧ Within (path t) := by
    dsimp only [path]
    rw [← unique x ini ode ht]
    exact (safe t ht).2.2.2
  exact v.physical rel (fun t ht ↦ (ok _ ht).1) (fun t ht ↦ (ok _ ht).2)
    (match_all path start rel)

theorem History.observations (early : History r 0 m a b) (cap : m ≤ 150000)
    (box : ‖x₀ - initial‖ ≤ 1/10^32)
    {u : ℝ → State 3} {T : ℝ} (init : u 0 = x₀)
    (ode : Follows acceleration u 0 T) (stop : (m:ℝ) ≤ T) (i : ℕ) (h : i ≤ m) :
    Matches (observation (r i)) (radial u i) (radialSpeed u i) := by
  rcases Nat.eq_zero_or_pos i with rfl|p
  · rw [Nat.cast_zero]
    obtain ⟨_,f⟩ := early.full
    exact match_moment early.start (at_start f box init)
  · obtain ⟨_,_,f,test⟩ := early.samples i p h
    rw [Nat.zero_add] at f
    exact match_moment test
      (early_end f (h.trans cap) box init ode ((Nat.cast_le.mpr h).trans stop))

theorem History.early (h : History r 0 m a b) (v : Verified r 0 m c)
    (cap : m ≤ 150000) (x₀ : State 3) (box : ‖x₀ - initial‖ ≤ 1/10^32) :
    Outcome x₀ m c := by
  obtain ⟨_,path⟩ := h.full
  rw [Nat.zero_add] at path
  have H := path.early (by omega) x₀ box
  rw [Nat.cast_mul,Nat.cast_ofNat,mul_div_cancel_left₀ _ (by norm_num : (128:ℝ) ≠ 0)] at H
  exact extract v H (fun _ init ode ↦ h.observations cap box init ode le_rfl)

theorem History.complete (left : History r 0 150000 a b) (right : History s 150000 n d e)
    (link : Interface a b d) (common : r 150000 = s 0)
    (v : Verified (stack r s 150000) 0 (150000+n) c) (cap : n ≤ 850000)
    (x₀ : State 3) (box : ‖x₀ - initial‖ ≤ 1/10^32) : Outcome x₀ (150000+n) c := by
  obtain ⟨_,p⟩ := left.full
  obtain ⟨_,q⟩ := right.full
  have H := p.later q link (by omega) x₀ box
  rw [Nat.cast_mul,Nat.cast_ofNat,mul_div_cancel_left₀ _ (by norm_num : (128:ℝ) ≠ 0)] at H
  refine extract v H ?_
  intro u init ode i hi
  by_cases small : i ≤ 150000
  · rw [left_at common small]
    exact left.observations le_rfl box init ode (Nat.cast_le.mpr (by omega)) i small
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_ge small)
  obtain ⟨_,_,h,test⟩ := right.samples j (by omega) (by omega)
  rw [right_at]
  exact match_moment test (late_end p h link (by omega) box init ode (Nat.cast_le.mpr hi))

theorem million (left : History r 0 150000 a b) (right : History s 150000 850000 d e)
    (link : Interface a b d) (common : r 150000 = s 0)
    (v : Verified (stack r s 150000) 0 1000000 4212)
    (x₀ : State 3) (box : ‖x₀ - initial‖ ≤ 1/10^32) :
    Outcome x₀ 1000000 4212 :=
  left.complete right link common v le_rfl x₀ box
end SS9L.Census
end
end
