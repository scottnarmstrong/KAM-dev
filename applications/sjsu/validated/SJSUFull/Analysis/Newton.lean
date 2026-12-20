/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Analysis.Constants
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel

/-!
Relative positions and actual relative velocities for three planets in
dimension d. The norms in the separation conclusion are sup norms.
-/

public section
noncomputable section
namespace SJSUAnalysis

open Set
variable {d : ℕ}

/-- Planet index first, then Cartesian component. -/
abbrev Configuration (d : ℕ) := Fin 3 → Fin d → ℝ
abbrev State (d : ℕ) := Configuration d × Configuration d

/-- Single-edge gravitational field. Separation is established separately,
so that division by zero is irrelevant on the resulting trajectory. -/
@[expose] def gravity (κ : ℝ) (q : Fin d → ℝ) : Fin d → ℝ :=
  (κ / Real.sqrt (∑ a, q a ^ 2) ^ 3) • q

/-- The contribution common to all planets subtracts the solar acceleration. -/
@[expose] def newton (κ : ℝ) (c : Fin 3 → ℝ) (q : Configuration d) : Configuration d :=
  fun i ↦ -gravity κ (q i) - (∑ j, c j • gravity κ (q j)) -
    ∑ j ∈ Finset.univ.erase i, c j • gravity κ (q i - q j)

/-- Simple polynomial lower bounds on the nominal path. -/
@[expose] def Apart (q : Configuration d) (solar pair : ℝ) : Prop :=
  (∀ i, solar ≤ ‖q i‖) ∧ (∀ i k, i ≠ k → pair ≤ ‖q i - q k‖)

theorem Apart.of_near {a b : Configuration d} (ha : Apart a (21/10) (11/10))
    (h : ‖b-a‖ ≤ 1/100) : Apart b 2 1 := by
  have one (i : Fin 3) : ‖b i - a i‖ ≤ 1/100 :=
    (norm_le_pi_norm (b-a) i).trans h
  constructor
  · intro i
    have hu := norm_le_norm_sub_add (a i) (b i)
    rw [norm_sub_rev] at hu
    linarith only [ha.1 i,hu,one i]
  · intro i k ne
    have hu := norm_le_norm_sub_add (a i - a k) (b i - b k)
    rw [norm_sub_rev (a i - a k), show (b i - b k) - (a i - a k) =
        (b i - a i) - (b k - a k) by abel] at hu
    linarith only [ha.2 _ _ ne,hu,one i,one k,norm_sub_le (b i - a i) (b k - a k)]

theorem locate {N : ℕ} (hN : 0 < N) {t : ℝ} (ht : t ∈ Icc 0 (years N)) :
    ∃ i < N, ∃ s ∈ window, t = years i + s := by
  induction N with
  | zero => exact (lt_irrefl _ hN).elim
  | succ k ih =>
    rcases le_total (years k) t with le | lt
    · rw [years_succ] at ht
      exact ⟨k, Nat.lt_succ_self k, t-years k, ⟨sub_nonneg.mpr le,
        sub_le_iff_le_add'.mpr ht.2⟩, (add_sub_cancel _ _).symm⟩
    · cases k with
      | zero =>
        rw [years_zero] at lt
        exact ⟨0, Nat.zero_lt_succ _,0,atStart,
          by rw [years_zero, zero_add]; exact le_antisymm lt ht.1⟩
      | succ k =>
        obtain ⟨i,hi,s,hs,eq⟩ := ih (Nat.zero_lt_succ _) ⟨ht.1,lt⟩
        exact ⟨i,Nat.lt_succ_of_lt hi,s,hs,eq⟩

variable {N : ℕ} {M B C ε D Q U V R ρ u : ℝ}
variable {v v' : ℕ → Vertex (Configuration d)} {j j' : ℕ → Jet (Configuration d)}
variable {A : Configuration d → Configuration d} {z x₀ : State d} {x : ℝ → State d}

/-- The exact positions are separated on the entire real interval, including
the open intervals between the input records. -/
theorem Parameters.apart (h : Parameters N M B C ε D Q U V R ρ u) (hN : 0 < N)
    (hp : Inputs A z N v j B C ε D Q U V u) (hx : ‖x₀-z‖ ≤ ρ)
    (hd : ∀ i, i < N → ∀ t ∈ window, Apart (((j i).center t).1) (21/10) (11/10))
    (hi : x 0 = x₀) (dx : Follows A x 0 (years N)) :
    ∀ t ∈ Icc 0 (years N), Apart (x t).1 2 1 := by
  obtain ⟨p,_,_,hpuniq,_,hpos⟩ :=
    (h.chain hp.vertices hp.jets hp.joins).confinement (h.inside hp hx)
  intro t ht
  rw [← hpuniq _ hi dx ht]
  obtain ⟨i,k,s,hs,rfl⟩ := locate hN ht
  apply (hd i k s hs).of_near
  apply le_trans (hpos i k s hs)
  dsimp only [ell]
  have b := (mul_le_mul_of_nonneg_left (h.cap k.le) h.B0).trans h.small
  linarith only [b, (hp.jets i k).ε_small]

/-- Conditional Newtonian stability theorem, with explicit positive separation
in max norm and existence and uniqueness on the closed interval. The inputs
are two sets of local mathematical checks. This theorem does not evaluate them. -/
theorem Parameters.newtonian (h : Parameters N M B C ε D Q U V R ρ u)
    {κ : ℝ} {c : Fin 3 → ℝ} (hN : 0 < N)
    (hp : Inputs (newton κ c) z N v j B C ε D Q U V u)
    (hm : Inputs (newton κ c) (flip z) N v' j' B C ε D Q U V u)
    (dp : ∀ i, i < N → ∀ t ∈ window, Apart (((j i).center t).1) (21/10) (11/10))
    (dm : ∀ i, i < N → ∀ t ∈ window, Apart (((j' i).center t).1) (21/10) (11/10))
    (hx : ‖x₀-z‖ ≤ ρ) :
    ∃ x, x 0 = x₀ ∧ Follows (newton κ c) x (-(years N)) (years N) ∧
      (∀ y, y 0 = x₀ → Follows (newton κ c) y (-(years N)) (years N) →
        EqOn x y (Icc (-(years N)) (years N))) ∧
      (∀ t ∈ Icc (-(years N)) (years N), Apart (x t).1 2 1) ∧
      ∀ i, i ≤ N → ‖x (years i) - (v i).center‖ ≤ 1/10^12 ∧
        ‖x (-(years i)) - flip (v' i).center‖ ≤ 1/10^12 := by
  obtain ⟨p,hi,dx,hu,hv⟩ := h.enclosure hp hm hx
  refine ⟨p,hi,dx,hu,?_,hv⟩
  have hpos := years_nonneg N
  intro t ht
  rcases le_total 0 t with l|l
  · exact h.apart hN hp hx dp hi (dx.right (neg_nonpos.mpr hpos)) t ⟨l,ht.2⟩
  · have hs : ‖flip x₀ - flip z‖ ≤ ρ := by rw [flip_dist]; exact hx
    have hr := h.apart hN hm hs dm (by simp only [neg_zero, hi])
      (dx.restrict hpos).reverseToZero (-t) ⟨neg_nonneg.mpr l,neg_le.mpr ht.1⟩
    simpa only [flip, neg_neg] using hr

end SJSUAnalysis
end
