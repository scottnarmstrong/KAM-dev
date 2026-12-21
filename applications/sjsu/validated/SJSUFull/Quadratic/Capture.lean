/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Quadratic.Seeds
public import SJSUFull.Quadratic.Ledger
import Mathlib.Tactic.NormNum

/-!
Interface to a specific pair of ledgers. A proposed trace supplies
only the local data, the matching block bounds and the prescribed
centers and frames. The scalar and projection checks are separate.
-/

public section
noncomputable section
namespace SJSUQuadratic.Finite
open SJSUAnalysis SJSURational SJSURational.Planar
open SJSUAnalysis.PlanarModel SJSUAnalysis.PlanarBridge

structure Checked (d : Ledger) : Prop where
  table : d.check = true
  supports : Seed.radius ≤ d.s
  margin : d.C*(1/10^15+1/2^160) ≤ d.s

structure Captured (d : Ledger) (p : Point 2) (y : Array ℤ) (a : Records) : Prop where
  included : d.Matches a
  initial : (a.node 0).point.z = p
  basis : (a.node 0).point.F = Seed.frame y

@[expose] def Both (d e : Ledger) :=
  ∃ a b, Captured d epoch Seed.forward a ∧ Captured e (reversePoint epoch) Seed.backward b

theorem Captured.cover {d : Ledger} {p : Point 2} {y : Array ℤ} {a : Records}
    (h : Captured d p y a) (ok : Checked d) {x : Rectangle}
    (inv : matrixMul (Seed.frame y) (Seed.inverse y) = eye 2)
    (test : ∀ i, x.bound p (Seed.inverse y) i ≤ Seed.radius) :
    x.Entry (d.witness a) (Seed.inverse y) d.s := by
  apply h.included.project ok.table
  · rw [h.basis]
    exact inv
  intro i
  rw [h.initial]
  exact (test i).trans ok.supports

namespace Both
variable {d e : Ledger} (h : Both d e) (hd : Checked d) (he : Checked e)
include h hd he

theorem physicalTest : Test (1/10^15) := by
  obtain ⟨a,b,ha,hb⟩ := h
  exact ⟨_,_,ha.included.enter hd.table ha.initial (by norm_num) hd.margin,
    hb.included.enter he.table hb.initial (by norm_num) he.margin⟩

theorem projected : Covers Seed.canonicalBox := by
  obtain ⟨a,b,ha,hb⟩ := h
  exact ⟨_,_,_,_,_,_,ha.cover hd Seed.first.inverse_eq Seed.first.first,
    hb.cover he Seed.second.inverse_eq Seed.second.first⟩

theorem frozen : Covers Seed.binaryBox := by
  obtain ⟨a,b,ha,hb⟩ := h
  exact ⟨_,_,_,_,_,_,ha.cover hd Seed.first.inverse_eq Seed.first.second,
    hb.cover he Seed.second.inverse_eq Seed.second.second⟩

end Both
end SJSUQuadratic.Finite
end
