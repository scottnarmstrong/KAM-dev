/-
Copyright (c) 2026. All rights reserved.
-/
module
public import SS9Wide.Rate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# First improvement using the original local step estimate
-/
@[expose] public section
noncomputable section
namespace SS9Wide.Baseline
open SS9 SS9.Million Set SS9L SS9L.Size

def cost (r : ℝ) : ℝ := (budget.resize r).rate

theorem rate : Rate cost := by
  intro r h u v j z x hr c reg init sol
  exact (c.resize r).increment (SS9Wide.admissible hr) reg init sol

def first : ℝ → ℝ := affine (2065/10^25) (126875/10^34)
def last : Barrier := ⟨3845/10^23,792/10^23,359/10^10,933000000000⟩

theorem first_ok : Envelope first earlyTime := by
  apply rate.linear (R := 2675/10^25)
  all_goals norm_num [earlyTime,ceiling,cost,Budget.resize,budget,Budget.rate,
    Budget.forcing,Budget.reach,Budget.joinError,stateUnit,matrixUnit]

theorem last_ok : Envelope last.radius lateTime := by
  apply rate.reciprocal
  · constructor <;> norm_num [last,Barrier.radius,lateTime,ceiling]
  · intro r hr
    norm_num [last,cost,Budget.resize,budget,Budget.rate,Budget.forcing,
      Budget.reach,Budget.joinError,stateUnit,matrixUnit]
    linarith only [hr.1,sq_nonneg r]

def radius : ℝ := 118/10^31

theorem ok : SS9Wide.Plan first last.radius (17490471*radius) (171654111*radius) := by
  refine ⟨first_ok,last_ok,?_,?_⟩ <;>
    norm_num [radius,entry,handoff,stateUnit,first,affine,last,Barrier.radius,earlyTime]

variable {m n : ℕ} {u v w z : SS9.Wide.Node}

theorem nearby (h : Part 0 19200000 n u v) (g : Part 19200000 128000000 m w z)
    (matchFrames : Interface u v w) (x₀ : State 3) (box : ‖x₀ - initial‖ ≤ 118/10^31) :
    Detailed x₀ 1000000 :=
  ok.million h g matchFrames (uniform_window box)

end SS9Wide.Baseline
end
end
