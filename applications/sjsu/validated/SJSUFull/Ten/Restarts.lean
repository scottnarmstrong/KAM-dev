/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SJSUFull.Ten.Reseed
public import SJSUFull.Ten.Result
public import SJSUFull.Shift.Family
import Mathlib.Tactic.NormNum

/-!
The same Boolean as for the original ten-million-year interval yields
64,000,002 new starting times with a million years on either side.
The boxes are centered at points of the exact central orbit.
-/
public section
noncomputable section
namespace SJSUReplay.Ten.Windows
open SJSUAnalysis SJSUAnalysis.PlanarModel SJSUAnalysis.Orbital SJSUAnalysis.PlanarRecords
open SJSUPacked SJSUShift

theorem one {a : Series} {rev : Bool} {z : State 2} (h : Ready a rev 40000000)
    (start : ‖z-readPoint (a.node 0).z 160‖ ≤ 1/2^160) :
    Patches (l^2) c z 10000000 4000000 (28/10^26) bands := by
  intro x ini dx k hk y hy
  have mesh : Mesh (newton (l^2) c) (4*10000000) (values a) (jets a) E D 1 L U V :=
    ⟨fun i hi => control (h.good i hi),fun _ => h.check,fun _ => h.join⟩
  have tr := trajectory h
  have c0 := mesh.control 0 (Nat.zero_le _)
  have s0 : Inside (values a 0) z (precise 0) := by
    apply c0.start
    rw [precise,Sparse.first]
    exact (mul_le_mul_of_nonneg_left start c0.C_nonneg).trans (by norm_num [L])
  obtain ⟨w,hw,hh⟩ := tr.vertex s0 hk.center ini (dx.restrict (years_mono hk.center))
  have small := hw.trans (central.bound false 0 hk.center).2
  have inside : Inside (values a k) y beginAt := by
    refine (mesh.control k hk.center).recenter small ?_ le_rfl
    rw [← hh]
    simpa only [sub_sub_sub_cancel_right] using hy
  have clear : Clear (4*10000000) (jets a) := by
    intro i hi t ht
    obtain ⟨_,hb⟩ := h.data hi
    exact (hb.edges.distance tenMillionAdmissible ht).apart (by decide)
  exact stable_inside mesh jumps (both k) (by decide) clear hk inside
    PlanarModel.solar.physical (PlanarModel.solar.sufficient SJSULong.Observed.marginsFit)
    finalAllowed (h.readings.nodes (by decide) PlanarModel.solar.physical SJSULong.Observed.fits)

theorem family {x y : Nat → SJSUTaylor.Tick} (h : test x y 4000 = true) :
    Family 10000000 4000000 (28/10^26) := by
  obtain ⟨⟨⟨hp,_⟩,hp'⟩,hn'⟩ := test_iff.mp h
  obtain ⟨a,p⟩ := of_blocks hp hp'
  obtain ⟨b,q⟩ := of_blocks hp hn'
  have centralOrbit := stability p q (by decide) le_rfl (x₀ := PlanarModel.center)
    (by rw [sub_self,norm_zero]; norm_num)
  apply from_windows (by decide)
  apply SJSUShift.windows
  · norm_num [years] at centralOrbit ⊢
    exact centralOrbit
  · apply one p
    rw [p.start,show SJSUReplay.initial false = Epoch.beginning.z from epoch_eq,
      Epoch.initialState]
    exact PlanarModel.initial
  · apply one q
    rw [q.start,initial_eq,reverse_read,Epoch.initialState,flip_dist]
    exact PlanarModel.initial

theorem million {p q : Nat → SJSUTaylor.Tick} (h : test p q 4000 = true) :
    ∃ x : ℝ → State 2, x 0 = PlanarModel.center ∧
      Follows (newton (l^2) c) x (-10000000) 10000000 ∧
      ∀ k, 4000000 ≤ k → k ≤ 36000000 → ∀ z, At x k z (28/10^26) →
        PlanarBridge.FullMillion z := by
  obtain ⟨x,ini,dx,every⟩ := family h
  refine ⟨x,ini,by simpa only [Nat.cast_ofNat] using dx,?_⟩
  intro k a b z hz
  have res := every k a (by omega) z hz
  rw [show years 4000000 = 1000000 by norm_num [years]] at res
  exact res

end SJSUReplay.Ten.Windows
end
