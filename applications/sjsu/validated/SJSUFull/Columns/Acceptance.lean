/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Columns.Block
public import SJSUFull.Flex.Flow

/-!
Insert any successfully checked block into the same chain of checkpoints
as the original computation, without evaluating the original proposer.
-/

public section
noncomputable section
namespace SJSUColumns
open SJSUTaylor

theorem isolated {rev : Bool} {k : Nat} {f : Nat → Tick}
    (h : checkBlock rev k f = true) :
    SJSUFlex.Checked observe rev f k (k+1) := by
  rw [block_eq] at h
  exact SJSUFlex.isolated (f := SJSUColumns.next) h

end SJSUColumns
end
