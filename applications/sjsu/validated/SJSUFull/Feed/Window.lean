/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Feed.Result
public import SJSUFull.Ten.Restarts
import Mathlib.Tactic.NormNum

/-!
The existing rescaling to one million years on either side of an
interior date needs only valid paths. It survives mixed proposals.
-/
public section
noncomputable section
namespace SJSUFeed
open SJSUAnalysis SJSUAnalysis.PlanarModel SJSUAnalysis.Orbital SJSUAnalysis.PlanarRecords
open SJSUPacked SJSUShift SJSUReplay SJSUReplay.Ten

theorem windows (h : Both ten 40000000) :
    Family 10000000 4000000 (28/10^26) := by
  obtain ⟨_,_,_,_,f,b⟩ := h
  obtain ⟨_,p⟩ := tenReady f
  obtain ⟨_,q⟩ := tenReady b
  have centralOrbit := stability p q (by decide) le_rfl (x₀ := PlanarModel.center)
    (by rw [sub_self,norm_zero]; norm_num)
  apply from_windows (by decide)
  apply SJSUShift.windows
  · norm_num [years] at centralOrbit ⊢
    exact centralOrbit
  · apply Windows.one p
    rw [p.start,show SJSUReplay.initial false = Epoch.beginning.z from epoch_eq,
      Epoch.initialState]
    exact PlanarModel.initial
  · apply Windows.one q
    rw [q.start,initial_eq,reverse_read,Epoch.initialState,flip_dist]
    exact PlanarModel.initial

end SJSUFeed
end
