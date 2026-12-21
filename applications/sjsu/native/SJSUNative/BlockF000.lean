/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Schedule.Range
public import SJSUFull.Schedule.Input
public meta import SJSUFull.Schedule.Input

/-!
One block of 10,000 quarter-year steps. The compiled evaluation adds
one compiler assumption to this proof and to every result that uses it.
-/

public section
namespace SJSUNative.BlockF000
open SJSUSchedule SJSUSchedule.Million

private theorem passed : block false 0 = true := by
  native_decide

theorem valid : Range measured false (input false) 0 1 :=
  isolated (k := 0) passed

#print axioms valid

end SJSUNative.BlockF000
