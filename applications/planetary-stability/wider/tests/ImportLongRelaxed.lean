/-
Copyright (c) 2026. All rights reserved.
-/
module
import LongRelaxed

/-! Recheck the public theorem in a fresh Lean process. -/
public section
open SS9 SS9L

example : SS9Wide.Result := LongRelaxed.all

example (x₀ : State 3) (box : ‖x₀ - initial‖ ≤ 3/10^28) :
    Size.Detailed x₀ 1000000 :=
  LongRelaxed.nearby x₀ box

#print axioms LongRelaxed.nearby
end
