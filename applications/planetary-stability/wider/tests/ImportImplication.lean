/-
Copyright (c) 2026. All rights reserved.
-/
module
import Implication

/-! Recheck the public theorem in a fresh Lean process. -/
public section
open SS9 SS9L

example {n m : ℕ} {u v w z : Wide.Node} (h : Size.Part 0 19200000 n u v)
    (g : Size.Part 19200000 128000000 m w z) (seam : Interface u v w)
    (x₀ : State 3) (box : ‖x₀ - initial‖ ≤ 3/10^28) : Size.Detailed x₀ 1000000 :=
  (SS9Wide.result h g seam).nearby x₀ box

#print axioms WideCheck.fromParts
end
