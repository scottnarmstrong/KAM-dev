/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUNative.DirectPath
public meta import SJSUNative.DirectPath
public import SJSUFull.Ten.Examples
public meta import SJSUFull.Ten.Examples
public import SJSUFull.Feed.Result
import Mathlib.Tactic.NormNum

/-!
A one-year test of the ten-million-year rules from the prescribed epoch,
in both directions. Each compiled equality contributes one compiler
assumption. The final statement uses just the eight intervals checked here.
-/

public section
namespace SJSUNative.Smoke
open SJSUTaylor SJSUReplay SJSUReplay.Ten.Sample SJSUFeed SJSUCluster

/-- Propose an endpoint. Only the subsequent check can justify its use. -/
@[expose] def endpoint : Nat → Tick → Tick
  | 0, s => s
  | n+1, s =>
    match advance ten Ten.trial s (observe s) with
    | none => s
    | some (t,_) => endpoint n t

private theorem forward :
    check ten Ten.trial false 0 4 forward0 (endpoint 4 forward0) = true := by
  native_decide

private theorem backward :
    check ten Ten.trial true 0 4 backward0 (endpoint 4 backward0) = true := by
  native_decide

theorem checked : Both ten 4 :=
  ⟨_,_,_,_,SJSUCluster.sound forward,SJSUCluster.sound backward⟩

noncomputable section
open SJSUAnalysis SJSUAnalysis.PlanarModel SJSUAnalysis.Canonical

theorem physical : Region 4 (1/10^25) :=
  tenRegion checked (by decide)

theorem exactOrbit : Method.Result (years 4) (fromPhysical l ν c PlanarModel.center) :=
  physical.exactOrbit (by norm_num)

#print axioms checked
#print axioms physical
#print axioms exactOrbit

end
end SJSUNative.Smoke
