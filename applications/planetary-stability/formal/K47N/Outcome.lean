/-
Copyright (c) 2026. All rights reserved.
-/
module
public import K47N.Route
public import K47N.NarrowProof
public import K47N.Result
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# An interval of accepted proposals gives a physical five-body orbit
-/
public section
namespace K47N
open K47

theorem next_correct : NextCorrect K47N.next := by
  intro p v w left h
  simp only [K47N.next,Bool.and_eq_true] at h
  obtain ⟨⟨⟨right,pos⟩,fields⟩,cols⟩ := h
  refine ⟨Narrow.correct p v w ?_,right⟩
  simp only [Narrow.verify,Bool.and_eq_true]
  exact ⟨⟨⟨⟨left,right⟩,pos⟩,fields⟩,cols⟩

variable {j n : ℕ} {v w : Packed.Node}

theorem Slice.orbit {test : Evaluation} (a : Slice test 0 j n v w)
    (ok : NextCorrect test) (cap : j ≤ 256000)
    (x₀ : State 3) (box : ‖x₀ - initial‖ ≤ 1/10^24) : Motion x₀ (j/1024) := by
  have H := (a.verified ok).inertial (by omega) x₀ box
  rwa [Nat.cast_mul,Nat.cast_ofNat,show 2*(j:ℝ)/2048 = j/1024 by ring] at H

theorem Slice.epoch {test : Evaluation} (a : Slice test 0 j n v w)
    (ok : NextCorrect test) (cap : j ≤ 256000) :
    Motion initial (j/1024) :=
  a.orbit ok cap initial (by rw [sub_self,norm_zero]; norm_num)

end K47N
end
