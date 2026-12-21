/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.PackedInput.Route
public import SJSUFull.Replay.PrefixResult

/-! Prefixes in the first block, with the original physical conclusions. -/

public section
noncomputable section
namespace SJSUWords
open SJSUReplay SJSUAnalysis SJSUAnalysis.PlanarModel SJSUAnalysis.PlanarRecords
open SJSUAnalysis.PlanarBridge SJSUAnalysis.Orbital

structure Stability (n : Nat) : Prop where
  exactOrbit : Method.Result (years n) (fromPhysical l ν c center)
  physical : ∀ z, ‖Canonical.input l μ ν z-center‖ ≤ 1/10^21 → Method.Result (years n) z
  canonical : ∀ z, ‖z-anchor‖ ≤ 7/10^24 → Method.Result (years n) z

variable {n : Nat}

theorem finish {α : Type} {f : Test α} (d : α → Jet)
    (ok : ∀ s a j b, accept s a (d j) b = f s a j b)
    (hp : 0 < n) (hn : n ≤ 10000) (h : Path f false n) (g : Path f true n) :
    Stability n := by
  obtain ⟨_,ha⟩ := h.prefix d ok hn
  obtain ⟨_,hb⟩ := g.prefix d ok hn
  have hh : n ≤ 4000000 := by omega
  exact ⟨Method.exactOrbit hp hh ha hb,fun _ => Method.physical hp hh ha hb,
    fun _ => Method.canonical hp hh ha hb⟩

theorem packed (hp : 0 < n) (hn : n ≤ 10000)
    (h : Path test false n) (g : Path test true n) : Stability n :=
  finish Input.read accept_eq hp hn h g

theorem lists (hp : 0 < n) (hn : n ≤ 10000)
    (h : Path accept false n) (g : Path accept true n) : Stability n :=
  finish id (fun _ _ _ _ => rfl) hp hn h g

end SJSUWords
