/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Analysis.Force
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Continuity of the inverse-square force, including the two summed terms. -/

public section
noncomputable section
namespace SJSUAnalysis
open Edge Set
variable {d : ℕ}

theorem gravity_continuous (κ : ℝ) {y : ℝ → Vec d} (hy : ContinuousOn y window)
    (h : ∀ t ∈ window, 0 < ‖y t‖) : ContinuousOn (fun t ↦ gravity κ (y t)) window := by
  have hh : ContinuousOn (fun s ↦ sqLen (y s)) window :=
    continuousOn_finsetSum _ (fun i _ ↦ (continuousOn_pi.mp hy i).pow 2)
  have hl : ContinuousOn (fun s ↦ len (y s)) window := hh.sqrt
  exact (continuousOn_const.div (hl.pow 3)
    (fun s hs ↦ pow_ne_zero _ ((h s hs).trans_le (norm_le_len _)).ne')).smul hy

theorem newton_continuous (κ : ℝ) (c : Fin 3 → ℝ)
    {q : ℝ → Configuration d} (hq : ContinuousOn q window)
    (h : ∀ t ∈ window, Apart (q t) 2 1) : ContinuousOn (fun t ↦ newton κ c (q t)) window := by
  have hg (i : Fin 3) : ContinuousOn (fun t ↦ gravity κ (q t i)) window :=
    gravity_continuous _ (continuousOn_pi.mp hq i) (fun s hs ↦
      lt_of_lt_of_le (by norm_num) ((h s hs).1 _))
  have solar : ContinuousOn (fun t ↦ ∑ k, c k • gravity κ (q t k)) window :=
    continuousOn_finsetSum (f := fun k t ↦ c k • gravity κ (q t k)) _
      (fun k _ ↦ (show ContinuousOn (fun _ : ℝ ↦ c k) window from continuousOn_const).smul (hg k))
  have edge (i k : Fin 3) (hne : i ≠ k) :
      ContinuousOn (fun t ↦ gravity κ (q t i - q t k)) window := by
    have d : ContinuousOn (fun t ↦ q t i - q t k) window :=
      (continuousOn_pi.mp hq i).sub (continuousOn_pi.mp hq k)
    exact gravity_continuous κ d (fun s hs ↦ lt_of_lt_of_le zero_lt_one
      ((h s hs).2 i k hne))
  have pairSum (i : Fin 3) :
      ContinuousOn (fun t ↦ ∑ k ∈ Finset.univ.erase i, c k • gravity κ (q t i - q t k))
        window :=
    continuousOn_finsetSum (f := fun k t ↦ c k • gravity κ (q t i - q t k)) _
      (fun k hk ↦ (show ContinuousOn (fun _ : ℝ ↦ c k) window from continuousOn_const).smul
        (edge i k (Finset.mem_erase.mp hk).1.symm))
  exact continuousOn_pi.mpr fun i ↦ ((hg i).neg.sub solar).sub (pairSum i)

theorem Distances.continuous {q : ℝ → Configuration d} (hd : d ≤ 3) (κ : ℝ) (c : Fin 3 → ℝ)
    (hq : ContinuousOn q window) (h : ∀ t ∈ window, Distances (q t))
    (u : Configuration d) (hu : ‖u‖ ≤ 1/100) :
    ContinuousOn (fun s ↦ newton κ c (q s + u)) window := by
  apply newton_continuous _ _ (hq.add continuousOn_const)
  intro t ht
  apply ((h _ ht).apart hd).of_near
  simpa only [Pi.add_apply,add_sub_cancel_left] using hu

end SJSUAnalysis
end
