/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Replay.Controls
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
Glue solutions with nonuniform allowances at the joins. The step lemma from
the main application is unchanged. Its two allowances now depend on the index.
-/

public section
noncomputable section
namespace SJSUReplay.Restarted
open Set SJSUAnalysis SJSUAnalysis.PlanarModel SJSUAnalysis.PlanarRecords
open SJSUPacked
variable {a : Series} {n i : Nat} {rev : Bool} (h : Restarted a rev n)
variable {x₀ : Phase} {x y : ℝ → Phase}

include h
theorem check (hi : i < n) :
    Valid (jet a i) (newton (l^2) c) (2/10^32) (2/10^16) 1 (B a i) := by
  obtain ⟨_,hp⟩ := (h.steps i hi).valid
  have hc := h.controlled hi.le
  have hf := hc.bound
  rw [value,(h.steps i hi).joins.initial] at hf
  have reg := planarRegime masses.gravity masses.exact
  exact (hp.residuals planarAdmissible masses reg.dim).valid reg
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hc.B_nonneg hf

theorem join (hi : i < n) :
    Joins (jet a i) (value a i) (value a (i+1)) (allowanceX i) (allowanceF i) := by
  have hh := (h.steps i hi).joins
  exact ⟨hh.start,hh.initial,hh.center,hh.frame,hh.V_nonneg⟩

variable (hn : n ≤ 4000000) (h₀ : Inside (value a 0) x₀ (radius a rev 0))

include hn
theorem small (hi : i < n) : B a i * radius a rev i ≤ 1/1000 :=
  (h.bound hn hi.le).trans (by norm_num)

theorem atStart (hi : i < n) {z : Phase} (hz : Inside (value a i) z (radius a rev i)) :
    ‖z-(jet a i).center 0‖ ≤ 1/1000 := by
  rw [← (h.join hi).start]
  exact ((h.controlled hi.le).enclose hz).trans (h.small hn hi)

include h₀
theorem atTime (hi : i ≤ n) (hx : x 0 = x₀)
    (dx : Follows (newton (l^2) c) x 0 (years i)) :
    Inside (value a i) (x (years i)) (radius a rev i) := by
  induction i with
  | zero => rw [years_zero,hx]; exact h₀
  | succ k ih =>
    have hv := ih (Nat.le_of_succ_le hi) (dx.restrict (years_mono (Nat.le_succ k)))
    rw [years_succ] at dx ⊢
    exact (h.check hi).next (h.join hi) (h.controlled hi) (h.small hn hi)
      (h.scalar hn hi) hv (dx.last (years_nonneg k))

theorem solve (hi : i ≤ n) :
    ∃ x, x 0 = x₀ ∧ Follows (newton (l^2) c) x 0 (years i) := by
  induction i with
  | zero => rw [years_zero]; exact baseCurve _ _
  | succ k ih =>
    obtain ⟨p,hp,dp⟩ := ih (Nat.le_of_succ_le hi)
    have hv := h.atTime hn h₀ (Nat.le_of_succ_le hi) hp dp
    obtain ⟨z,hz⟩ := (h.check hi).existsOrbit (h.atStart hn hi hv)
    let q := fun t => z (t-years k)
    have he : p (years k) = q (years k) := by simp only [q,sub_self,hz.1]
    rw [years_succ]
    exact ⟨glue (years k) p q,(glue_left _ _ _ (years_nonneg k)).trans hp,
      dp.glue (hz.translate (years k)) (years_nonneg k)
        (le_add_of_nonneg_right (by norm_num)) he⟩

theorem unique (hi : i ≤ n)
    (hx : x 0 = x₀) (dx : Follows (newton (l^2) c) x 0 (years i))
    (hy : y 0 = x₀) (dy : Follows (newton (l^2) c) y 0 (years i)) :
    EqOn x y (Icc 0 (years i)) := by
  induction i with
  | zero =>
    rw [years_zero,Icc_self]
    intro t ht
    rw [mem_singleton_iff.mp ht,hx,hy]
  | succ k ih =>
    have step := years_mono (Nat.le_succ k)
    have prev := ih (Nat.le_of_succ_le hi) (dx.restrict step) (dy.restrict step)
    have he : x (years k) = y (years k) := prev ⟨years_nonneg _,le_rfl⟩
    have hv := h.atTime hn h₀ (Nat.le_of_succ_le hi) hx (dx.restrict step)
    rw [years_succ] at dx dy ⊢
    have hy' := dy.last (years_nonneg k)
    rw [← he] at hy'
    have curr := (h.check hi).uniqueOrbit (h.atStart hn hi hv) (dx.last (years_nonneg k)) hy'
    intro t ht
    rcases le_total t (years k) with l | r
    · exact prev ⟨ht.1,l⟩
    have hm : t-years k ∈ window :=
      ⟨sub_nonneg.mpr r,sub_le_iff_le_add'.mpr ht.2⟩
    simpa only [add_sub_cancel] using curr hm

end SJSUReplay.Restarted
end
