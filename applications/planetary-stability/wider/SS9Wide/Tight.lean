/-
Copyright (c) 2026. All rights reserved.
-/
module
public import SS9Wide.Refined
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Ten thousand times the original side length, using the same two tapes
-/
@[expose] public section
noncomputable section
namespace SS9Wide.Tight
open SS9 SS9.Million Set SS9L SS9L.Size

def first : ℝ → ℝ := affine (186/10^23) (326/10^31)
def last : Barrier := ⟨111/10^21,193/10^22,348/10^10,313000000000⟩

theorem first_ok : Envelope first earlyTime := by
  apply tightRate.linear (R := 2017/10^24)
  all_goals norm_num [earlyTime,ceiling,tightCost,charge,tightReach,Budget.resize,budget,
    Budget.joinError,stateUnit,matrixUnit]

theorem last_ok : Envelope last.radius lateTime := by
  apply tightRate.reciprocal
  · constructor <;> norm_num [last,Barrier.radius,lateTime,ceiling]
  · intro r hr
    norm_num [last,tightCost,charge,tightReach,Budget.resize,budget,Budget.joinError,
      stateUnit,matrixUnit]
    linarith only [hr.1,sq_nonneg r]

def radius : ℝ := 106/10^30

theorem ok : SS9Wide.Plan first last.radius (17490471*radius) (171654111*radius) := by
  refine ⟨first_ok,last_ok,?_,?_⟩ <;>
    norm_num [radius,entry,handoff,stateUnit,first,affine,last,Barrier.radius,earlyTime]

variable {m n : ℕ} {u v w z : SS9.Wide.Node}

theorem nearby (h : Part 0 19200000 n u v) (g : Part 19200000 128000000 m w z)
    (matchFrames : Interface u v w) (x₀ : State 3) (box : ‖x₀ - initial‖ ≤ 106/10^30) :
    Detailed x₀ 1000000 :=
  ok.million h g matchFrames (uniform_window box)

end SS9Wide.Tight
end
end
