/-
Copyright (c) 2026. All rights reserved.
-/
module
public import SS9L.Route
public import SS9L.NarrowProof
public import SS9L.Connect
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# An interval of accepted proposals gives a physical ten-body orbit
-/
public section
namespace SS9L
open SS9

theorem next_correct : NextCorrect SS9L.next := by
  intro p v w left h
  simp only [SS9L.next,Bool.and_eq_true] at h
  obtain ⟨⟨⟨right,pos⟩,fields⟩,cols⟩ := h
  refine ⟨Narrow.correct p v w ?_,right⟩
  simp only [Narrow.verify,Bool.and_eq_true]
  exact ⟨⟨⟨⟨left,right⟩,pos⟩,fields⟩,cols⟩

end SS9L
end
