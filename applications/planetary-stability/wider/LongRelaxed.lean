/-
Copyright (c) 2026. All rights reserved.
-/
module
public import SS9Wide.Result
import LongFrom0To19200000
import LongFrom19200000To128000000

/-!
# Apply the new estimates to the two already certified legs

This last file requires both original root objects. The numerical
evaluator and the individual time-step records are not loaded here.
-/
public section
namespace LongRelaxed
open SS9 SS9L

theorem all : SS9Wide.Result :=
  SS9Wide.result LongFrom0To19200000.valid LongFrom19200000To128000000.valid
    ⟨rfl,rfl,rfl,rfl⟩

theorem nearby (x₀ : State 3) (box : ‖x₀ - initial‖ ≤ 3/10^28) :
    Size.Detailed x₀ 1000000 :=
  all.nearby x₀ box

#print axioms LongRelaxed.all
end LongRelaxed
end
