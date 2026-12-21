/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Refined.Reader
public import SJSUFull.TenGyr.Result
public import SJSUFull.Batched.Equivalence
import Mathlib.Tactic.Positivity

/-!
The proposed high-precision weights have no correctness assumption. Each
successful path supplies a jet that passes the original interval condition.
Use the same scalar comparison and the same Newtonian conclusion.
-/

public section
noncomputable section
namespace SJSUFeed.Refined
open SJSUTaylor SJSUReplay SJSUAnalysis SJSUAnalysis.PlanarModel
open SJSUAnalysis.PlanarRecords SJSUAnalysis.PlanarBridge SJSUAnalysis.Orbital

theorem interval (d : Jet) :
    rules.interval d = TenGyr.interval (SJSUReplay.Refined.refine d) := by
  unfold rules
  dsimp only
  rw [SJSUReplay.Batched.interval_eq,SJSUReplay.Symmetric.tenGyr_eq]

theorem ready {rev : Bool} {n : Nat} {s t : Tick} (h : rules.Segment rev 0 n s t) :
    ∃ a : Series, TenGyr.Ready TenGyr.design a rev n := by
  obtain ⟨a,b,c,d⟩ := supplied h
  refine ⟨⟨a.node,fun i => SJSUReplay.Refined.refine (a.jet i)⟩,b,c,?_⟩
  intro i hi
  obtain ⟨w,ok,last⟩ := d i hi
  rw [interval] at ok
  exact ⟨w,ok,last⟩

theorem region {n : Nat} (h : Both rules n) (hn : n ≤ 40000000000) :
    Region n (1/10^34) := by
  obtain ⟨_,_,_,_,f,b⟩ := h
  obtain ⟨_,a⟩ := ready f
  obtain ⟨_,d⟩ := ready b
  intro z hx
  have ht : 0 < years n := by
    have := f.tests.positive
    unfold years
    positivity
  exact reconstruct scaling planarClearances (transfer scaling
    ((neg_lt_zero.mpr ht).trans ht) ⟨neg_nonpos.mpr ht.le,ht.le⟩
    (TenGyr.fits.stability a d f.tests.positive hn hx))

end SJSUFeed.Refined
end
