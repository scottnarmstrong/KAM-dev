/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.TenGyr.Stability
public import SJSUFull.Feed.Result
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
A two-sided, integer-checkable condition for the planar Newtonian problem.
The scalar comparison is proved here. Confinement for ten billion years
remains conditional on two accepted paths of forty billion quarter years.
-/

public section
noncomputable section
namespace SJSUReplay.TenGyr
open SJSUAnalysis

@[expose] def R : ℝ := 10101/10^27
@[expose] def C : ℝ := 101000000000

/-- Comparison with the error budget at the full design horizon. -/
theorem margin :
    design.ticks*ordinary C R +
      (↑(design.ticks/10000 : Nat) : ℝ)*(restart C R-ordinary C R) ≤ 839830/10^6*R := by
  norm_num [design,Giga.Plan.ticks,C,R,restart,ordinary,price,delta,forcing,ell]

theorem fits : Fits design C R (1/10^34) := by
  constructor
  · constructor <;> norm_num [design,C]
  · norm_num [C]
  · norm_num [R]
  · norm_num [R]
  · norm_num
  · norm_num [C,R]
  exact margin.trans (by norm_num [R])

end SJSUReplay.TenGyr

namespace SJSUFeed
open SJSUTaylor SJSUReplay SJSUAnalysis SJSUAnalysis.PlanarModel
open SJSUAnalysis.PlanarRecords SJSUAnalysis.PlanarBridge SJSUAnalysis.Orbital

theorem tenGyrReady {rev : Bool} {n : Nat} {s t : Tick}
    (h : tenGyr.Segment rev 0 n s t) :
    ∃ a : Series, TenGyr.Ready TenGyr.design a rev n := by
  obtain ⟨a,b,c,d⟩ := supplied h
  exact ⟨⟨a.node,fun i => TenGyr.upgrade (a.jet i)⟩,b,c,d⟩

theorem tenGyrRegion {n : Nat} (h : Both tenGyr n) (hn : n ≤ 40000000000) :
    Region n (1/10^34) := by
  obtain ⟨_,_,_,_,f,b⟩ := h
  obtain ⟨_,a⟩ := tenGyrReady f
  obtain ⟨_,d⟩ := tenGyrReady b
  intro z hx
  have ht : 0 < years n := by
    have := f.tests.positive
    unfold years
    positivity
  exact reconstruct scaling planarClearances (transfer scaling
    ((neg_lt_zero.mpr ht).trans ht) ⟨neg_nonpos.mpr ht.le,ht.le⟩
    (TenGyr.fits.stability a d f.tests.positive hn hx))

theorem tenBillionYears (h : Both tenGyr 40000000000)
    {z : Canonical.Phase 2} (hx : ‖Canonical.input l μ ν z-PlanarModel.center‖ ≤ 1/10^34) :
    Method.Result 10000000000 z := by
  have g := tenGyrRegion h le_rfl z hx
  rwa [show years 40000000000 = 10000000000 by norm_num [years]] at g

theorem tenBillionExact (h : Both tenGyr 40000000000) :
    Method.Result 10000000000 (fromPhysical l ν c PlanarModel.center) := by
  have g := (tenGyrRegion h le_rfl).exactOrbit (by norm_num)
  rwa [show years 40000000000 = 10000000000 by norm_num [years]] at g

theorem tenBillionCanonical (h : Both tenGyr 40000000000) {z : Canonical.Phase 2}
    (hx : ‖z-fromPhysical l ν c PlanarModel.center‖ ≤ (1/10^34)/139) :
    Method.Result 10000000000 z := by
  have g := (tenGyrRegion h le_rfl).canonical hx
  rwa [show years 40000000000 = 10000000000 by norm_num [years]] at g

theorem tenBillionSeparated (h : Both tenGyr 40000000000) {z : Canonical.Phase 2}
    (hx : ‖Canonical.input l μ ν z-PlanarModel.center‖ ≤ 1/10^34) :
    SJSULP.NoCrossing z (l*10000000000) := by
  have g := (tenGyrRegion h le_rfl).separated hx
  rwa [show years 40000000000 = 10000000000 by norm_num [years]] at g

end SJSUFeed
end
