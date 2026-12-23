/-
Copyright (c) 2026. All rights reserved.
Adapted from the SJSU continuity argument.
-/
module
public import SS9.Force
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Continuity of the inverse-square force, including the two summed terms. -/

public section
noncomputable section
namespace SS9
open Edge Set
variable {n d : ℕ}

/-- Strict separation in the physical Euclidean metric on both classes of edge. -/
@[expose] def Separated (q : Positions n d) : Prop :=
  (∀ i, 27/100 ≤ len (q i)) ∧ (∀ i k, i ≠ k → 12/100 ≤ len (q i - q k))

theorem Distances.separated {q u : Positions n d} (hq : Distances q)
    (hd : d ≤ 3) (hu : ‖u‖ ≤ 1/1000) : Separated (q+u) := by
  constructor
  · intro i
    apply le_trans _ (sublower hd (q i) (u i))
    linarith only [hq.solar_bound i,(norm_le_pi_norm _ i).trans hu]
  · intro i k ne
    rw [Pi.add_apply, Pi.add_apply, add_sub_add_comm]
    apply le_trans _ (sublower hd (q i-q k) (u i-u k))
    linarith only [hq.pair_bound ne,pair_small hu i k]

variable {S : Set ℝ}

theorem gravity_continuous (κ : ℝ) {y : ℝ → Vec d} (hy : ContinuousOn y S)
    (h : ∀ t ∈ S, 0 < len (y t)) : ContinuousOn (fun t ↦ gravity κ (y t)) S := by
  have hh : ContinuousOn (fun s ↦ sqLen (y s)) S :=
    continuousOn_finsetSum _ (fun i _ ↦ (continuousOn_pi.mp hy i).pow 2)
  have hl : ContinuousOn (fun s ↦ len (y s)) S := hh.sqrt
  exact (continuousOn_const.div (hl.pow 3)
    (fun s hs ↦ pow_ne_zero _ (h s hs).ne')).smul hy

theorem newton_continuous (κ : ℝ) (c : Fin n → ℝ)
    {q : ℝ → Positions n d} (hq : ContinuousOn q S)
    (h : ∀ t ∈ S, Separated (q t)) : ContinuousOn (fun t ↦ newton κ c (q t)) S := by
  have hg (i : Fin n) : ContinuousOn (fun t ↦ gravity κ (q t i)) S :=
    gravity_continuous _ (continuousOn_pi.mp hq i) (fun s hs ↦
      lt_of_lt_of_le (by norm_num) ((h s hs).1 _))
  have solar : ContinuousOn (fun t ↦ ∑ k, c k • gravity κ (q t k)) S :=
    continuousOn_finsetSum (f := fun k t ↦ c k • gravity κ (q t k)) _
      (fun k _ ↦ (show ContinuousOn (fun _ : ℝ ↦ c k) S from continuousOn_const).smul (hg k))
  have edge (i k : Fin n) (hne : i ≠ k) :
      ContinuousOn (fun t ↦ gravity κ (q t i - q t k)) S := by
    have d : ContinuousOn (fun t ↦ q t i - q t k) S :=
      (continuousOn_pi.mp hq i).sub (continuousOn_pi.mp hq k)
    exact gravity_continuous κ d (fun s hs ↦ lt_of_lt_of_le (by norm_num)
      ((h s hs).2 i k hne))
  have pairSum (i : Fin n) :
      ContinuousOn (fun t ↦ ∑ k ∈ Finset.univ.erase i, c k • gravity κ (q t i - q t k))
        S :=
    continuousOn_finsetSum (f := fun k t ↦ c k • gravity κ (q t i - q t k)) _
      (fun k hk ↦ (show ContinuousOn (fun _ : ℝ ↦ c k) S from continuousOn_const).smul
        (edge i k (Finset.mem_erase.mp hk).1.symm))
  exact continuousOn_pi.mpr fun i ↦ ((hg i).neg.sub solar).sub (pairSum i)

/-- All analytic estimates needed by the generic arc theorem follow from
the gravitational parameters and measured separations of the proposed arc. -/
theorem regular_of_distances {κ : ℝ} {c : Fin n → ℝ} {h : ℝ}
    {j : Arc (Positions n d)}
    (reg : Regime d κ c)
    (hd : ∀ t ∈ Icc 0 h, Distances (j.state t).1)
    (hc : ContinuousOn j.state (Icc 0 h)) :
    j.Regular (newton κ c) (newtonJac κ c) h := by
  constructor
  · intro u hu
    exact newton_continuous κ c (hc.fst.add continuousOn_const)
      (fun t ht ↦ (hd _ ht).separated reg.dim hu)
  · intro t ht u hu v hv
    exact reg.force_lip (hd t ht) hu hv
  · intro t ht
    exact reg.linear (hd t ht)
  · intro t ht u hu
    exact reg.expansion (hd t ht) hu

end SS9
end
end
