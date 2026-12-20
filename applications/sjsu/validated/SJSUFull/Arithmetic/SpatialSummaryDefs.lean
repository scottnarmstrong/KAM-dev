/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Std

/-!
Numerical summary for the spatial logs. Each Row is a literal BLOCK line.
This file checks the reduction of the supplied records, the aggregate
error comparison and the element inequalities. It does not check the
provenance of each number or execute any of the hidden steps.
-/

public section
namespace SpatialSummary

structure Range where
  low : Nat
  high : Nat

structure Observations where
  aj : Range
  ej : Range
  asat : Range
  esat : Range
  au : Range
  eu : Range

structure Row where
  startTick : Nat
  endTick : Nat
  frame : Nat
  inverse : Nat
  defect : Nat
  obs : Observations

structure Summary where
  endTick : Nat
  valid : Bool
  weighted : Nat
  peakStart : Nat
  obs : Observations

@[expose] def join (a b : Range) : Range :=
  ⟨min a.low b.low, max a.high b.high⟩

@[expose] def merge (a b : Observations) : Observations :=
  ⟨join a.aj b.aj, join a.ej b.ej, join a.asat b.asat, join a.esat b.esat,
    join a.au b.au, join a.eu b.eu⟩

@[expose] def ordered (x : Range) : Bool := decide (x.low ≤ x.high)
@[expose] def wellOrdered (x : Observations) : Bool :=
  ordered x.aj && ordered x.ej && ordered x.asat && ordered x.esat &&
  ordered x.au && ordered x.eu

@[expose] def appendRow (s : Summary) (r : Row) : Summary :=
  let ok := s.valid && (s.endTick == r.startTick) && (r.endTick == r.startTick + 10000) &&
    decide (0 < r.frame) && decide (0 < r.inverse) &&
    decide (r.frame ≤ 6*2^48) && decide (r.inverse ≤ 11000000*2^32) &&
    decide (r.defect ≤ 2^36) && wellOrdered r.obs
  ⟨r.endTick, ok, s.weighted + r.inverse * (r.frame+1)^2,
    if s.endTick == 0 then r.inverse else s.peakStart, merge s.obs r.obs⟩

@[expose] def emptyRange : Range := ⟨2^80, 0⟩
@[expose] def empty : Summary :=
  let e := emptyRange
  ⟨0, true, 0, 0, ⟨e,e,e,e,e,e⟩⟩

end SpatialSummary
