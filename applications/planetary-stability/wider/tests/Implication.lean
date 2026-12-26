/-
Copyright (c) 2026. All rights reserved.
-/
module
public import SS9Wide.Result

/-! Test the exact final interface with the two certificate statements
as explicit hypotheses. This module has no numerical inputs. -/
public section
namespace WideCheck
open SS9 SS9L

theorem fromParts (u v w z : Wide.Node) (state : ℕ → ℤ)
    (h : Size.Part 0 19200000 19355898
      {u with frame := Join.Later.first} {v with frame := Join.Later.last, state := state})
    (g : Size.Part 19200000 128000000 109099702
      {w with frame := Join.Later.later, state := state} z) : SS9Wide.Result :=
  SS9Wide.result h g ⟨rfl,rfl,rfl,rfl⟩

#print axioms SS9Wide.result
#print axioms WideCheck.fromParts
#print axioms SS9Wide.Full.nearby
#print axioms SS9Wide.Full.family
#print axioms SS9Wide.displaced
#print axioms SS9Wide.independent
#print axioms SS9Wide.Limit.uniform_ceiling
end WideCheck
end
