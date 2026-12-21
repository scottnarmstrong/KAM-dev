/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Reserve.Plan
public import SJSUFull.Giga.Charges
import Mathlib.Tactic.NormNum

/-!
The initial frame radius affects the quadratic error at every step.
A tenfold decrease of the physical half-width leaves room for a larger
inverse without changing the arithmetic of the local test.
-/
public section
noncomputable section
namespace SJSUReplay.Giga
open SJSUAnalysis

theorem fitsBillionTight : Fits billion 11011000000 (11012/10^25) (1/10^31) := by
  constructor
  · constructor <;> norm_num [billion]
  all_goals norm_num [billion,Plan.ticks,restart,ordinary,price,delta,forcing,ell]

theorem fitsReserve : Fits reserve 26026000000 (26027/10^26) (1/10^32) := by
  constructor
  · constructor <;> norm_num [reserve]
  all_goals norm_num [reserve,Plan.ticks,restart,ordinary,price,delta,forcing,ell]

/-- A rounded-up bound for the full charge as a fraction of the frame radius. -/
@[expose] def Within (p : Plan) (C R x : ℝ) : Prop :=
  p.ticks*ordinary C R + (↑(p.ticks/10000 : Nat) : ℝ)*(restart C R-ordinary C R) ≤ x*R

theorem tighterCharge : Within billion 11011000000 (11012/10^25) (883548/10^6) := by
  norm_num [Within,billion,Plan.ticks,restart,ordinary,price,delta,forcing,ell]

theorem reserveCharge : Within reserve 26026000000 (26027/10^26) (861096/10^6) := by
  norm_num [Within,reserve,Plan.ticks,restart,ordinary,price,delta,forcing,ell]

end SJSUReplay.Giga
end
