/-
Copyright (c) 2026. All rights reserved.
-/
module
public import SS9Wide.Inverse

/-!
# Exact sums of all 54 row bounds

The two data maps act on positions and scaled velocities. The
change-of-frame map acts on unweighted coefficient increments.
-/
@[expose] public section
namespace SS9Wide
open SS9.Join

def totalWeightOf (P : Rows) (w : Nat → Nat) := sumTo (weighted P w) 54

theorem inverse_sum :
    totalWeightOf proposed uniform ≤ 50362116 * 32 * (unit:Int) := by
  decide +kernel

theorem product_sum :
    totalWeightOf Later.data.total uniform ≤ 3234585955 * 32 * (unit:Int) := by
  decide +kernel

theorem change_sum :
    totalWeightOf Later.data.change (fun _ ↦ 1) ≤ 4174 * (unit:Int) := by
  decide +kernel

end SS9Wide
end
