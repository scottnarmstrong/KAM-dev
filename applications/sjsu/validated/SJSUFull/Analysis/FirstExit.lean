/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Analysis.Changes
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith

/-! Continuous induction on one interval between successive vertices. -/
public section
noncomputable section
namespace SJSUAnalysis.Orbital
open Set Edge Filter
open scoped Topology
variable {d : ℕ} {a b κ s t : ℝ} {c : Fin 3 → ℝ} {x : ℝ → State d} {m : Fin 3 → Margins}

namespace Motion
variable (h : Motion κ c x a b)
include h

theorem closed (m : Fin 3 → Margins) :
    IsClosed ({t | Safe κ c m (x t)} ∩ Icc a b) := by
  let A (i : Fin 3) := Icc a b ∩ (inverseAxis κ c x i ⁻¹'
    Icc (1/(m i).outer.hi) (1/(m i).outer.lo))
  let E (i : Fin 3) := Icc a b ∩ ((fun s ↦ len (vector κ c x i s)) ⁻¹' Iic (m i).outer.emax)
  have he : {t | Safe κ c m (x t)} ∩ Icc a b = ⋂ i, (A i ∩ E i) := by
    ext t
    rw [mem_iInter]
    constructor
    · rintro ⟨hs,ht⟩ i
      exact ⟨⟨ht,⟨(hs i).low,(hs i).high⟩⟩,⟨ht,(hs i).ecc⟩⟩
    · intro hs
      exact ⟨fun i ↦ ⟨(hs i).1.2.1,(hs i).1.2.2,(hs i).2.2⟩,(hs 0).1.1⟩
  rw [he]
  apply isClosed_iInter
  intro i
  exact ((h.continuousAlpha i).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Icc).inter
    ((h.continuousEcc i).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic)

theorem neighborhood (ht : t ∈ Ico a b) (hi : Interior κ c m (x t)) :
    {s | Safe κ c m (x s)} ∈ 𝓝[>] t := by
  have sub : 𝓝[>] t ≤ 𝓝[Icc a b] t :=
    le_trans (nhdsWithin_mono _ Ioi_subset_Ici_self)
      (nhdsWithin_le_of_mem (Icc_mem_nhdsGE_of_mem ht))
  apply sub
  change ∀ᶠ s in 𝓝[Icc a b] t, ∀ i, Guarded (m i).outer (gm κ c i) ((x s).1 i) ((x s).2 i)
  apply eventually_all.mpr
  intro i
  have ht' := Ico_subset_Icc_self ht
  have ha : ∀ᶠ s in 𝓝[Icc a b] t,
      inverseAxis κ c x i s ∈ Ioo (1/(m i).outer.hi) (1/(m i).outer.lo) :=
    (h.continuousAlpha i t ht') (Ioo_mem_nhds (hi i).low (hi i).high)
  have he : ∀ᶠ s in 𝓝[Icc a b] t, len (vector κ c x i s) < (m i).outer.emax :=
    (h.continuousEcc i t ht') (Iio_mem_nhds (hi i).ecc)
  exact (ha.and he).mono fun _ hs ↦ ⟨hs.1.1.le,hs.1.2.le,hs.2.le⟩

theorem region (hm : Sufficient c m) (h₀ : Bounded κ c (nodes m) (x a)) (width : b-a ≤ 1/4) :
    ∀ t ∈ Icc a b, Safe κ c m (x t) := by
  have hstart : Safe κ c m (x a) := fun i ↦ ((hm.bands i).start (h₀ i)).guarded
  suffices Icc a b ⊆ {t | Safe κ c m (x t)} from fun _ ht ↦ this ht
  apply (h.closed m).Icc_subset_of_forall_mem_nhdsGT_of_Icc_subset hstart
  intro t ht hs
  apply h.neighborhood ht
  have hw : |t-a| ≤ 1/4 := by
    rw [abs_of_nonneg (sub_nonneg.mpr ht.1)]
    linarith only [ht.2,width]
  exact (h.restrict le_rfl ht.2.le).interior hm (fun _ hz ↦ hs hz)
    (left_mem_Icc.mpr ht.1) (right_mem_Icc.mpr ht.1) h₀ hw

theorem interval (hm : Sufficient c m) (h₀ : Bounded κ c (nodes m) (x a))
    (h₁ : Bounded κ c (nodes m) (x b)) (width : b-a ≤ 1/4) :
    ∀ t ∈ Icc a b, Bounded κ c (results m) (x t) := by
  have safe := h.region hm h₀ width
  intro t ht
  have hab := ht.1.trans ht.2
  rcases le_total (t-a) (1/8) with l | l
  · exact h.target hm safe (left_mem_Icc.mpr hab) ht h₀
      (by rwa [abs_of_nonneg (sub_nonneg.mpr ht.1)])
  · refine h.target hm safe (right_mem_Icc.mpr hab) ht h₁ ?_
    rw [abs_of_nonpos (sub_nonpos.mpr ht.2)]
    linarith only [l,width]

end Motion
end SJSUAnalysis.Orbital
end
