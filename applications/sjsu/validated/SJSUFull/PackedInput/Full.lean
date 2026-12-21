/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.PackedInput.Blocks
public import SJSUFull.PackedInput.Result

/-! No change in the physical conclusions when multiple rows are used. -/

public section
noncomputable section
namespace SJSUWords
open SJSUReplay SJSUAnalysis SJSUAnalysis.PlanarModel SJSUAnalysis.PlanarRecords
open SJSUAnalysis.PlanarBridge SJSUAnalysis.Orbital

/-- Both directions can be assembled from separately checked segments. -/
theorem through {n : Nat} (hp : 0 < n) (hn : n ≤ 4000000)
    (h : FromEpoch false n) (g : FromEpoch true n) : Stability n := by
  obtain ⟨_,ha⟩ := h.prefix
  obtain ⟨_,hb⟩ := g.prefix
  exact ⟨Method.exactOrbit hp hn ha hb,fun _ => Method.physical hp hn ha hb,
    fun _ => Method.canonical hp hn ha hb⟩

theorem packedFullTest (h : FromEpoch false 4000000) (g : FromEpoch true 4000000) :
    SJSUPacked.FullTest := by
  obtain ⟨_,ha⟩ := h.prefix
  obtain ⟨_,hb⟩ := g.prefix
  exact Method.prefixes ha hb

theorem packedMillion (h : FromEpoch false 4000000) (g : FromEpoch true 4000000) :
    FullMillion (fromPhysical l ν c center) :=
  fullMillionExact (packedFullTest h g)

end SJSUWords
