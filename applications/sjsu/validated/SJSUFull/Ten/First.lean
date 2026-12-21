/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Ten.Examples
public import SJSUFull.Ten.Grouping
public import SJSUFull.Ten.Result
import Mathlib.Tactic.NormNum

/-!
The two examples at the epoch suffice for a 2,500-year conclusion
in both directions if the corresponding Booleans are proved true.
A late block alone gives no orbit from the epoch.
-/
public section
noncomputable section
namespace SJSUReplay.Ten.Sample
open SJSUAnalysis SJSUAnalysis.PlanarModel SJSUAnalysis.PlanarBridge
open SJSUAnalysis.PlanarRecords SJSUAnalysis.Orbital

theorem first_iff (rev : Bool) :
    check rev 0 = true ↔
      block rev 0 (if rev then backward0 else forward0)
        (if rev then backward1 else forward1) = true := by
  cases rev <;> rfl

variable (f : check false 0 = true) (b : check true 0 = true)
include f b

theorem accepted : ∃ x y, test x y 1 = true :=
  assemble (by decide : 0+1 ≤ 4000)
    (isolated ((first_iff false).mp f)) (isolated ((first_iff true).mp b))

theorem physical {z : Canonical.Phase 2}
    (hx : ‖Canonical.input l μ ν z - PlanarModel.center‖ ≤ 1/10^25) :
    FourBody ν μ z (l*(-2500)) (l*2500) bands millionFloors := by
  obtain ⟨_,_,h⟩ := accepted f b
  have t := SJSUReplay.Ten.physical h hx
  rwa [show (2500:ℝ)*(↑(1 : Nat)) = 2500 by norm_num] at t

theorem exactInput :
    SJSULP.Joint (fromPhysical l ν c PlanarModel.center) (l*(-2500)) (l*2500) := by
  apply SJSULP.joint
  apply physical f b
  rw [physical_inverse scaling,sub_self,norm_zero]
  norm_num

end SJSUReplay.Ten.Sample
end
