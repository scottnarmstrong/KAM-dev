/-
Copyright (c) 2026. All rights reserved.
-/
module
public import SS9Wide.Tight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A joint bound on the two images of an initial perturbation

The input need not be a cube or a single point. Any combination of
initial coordinates satisfying the explicit norm test is allowed.
-/
@[expose] public section
noncomputable section
namespace SS9Wide
open SS9 SS9.Million Set SS9L SS9L.Size

def costOf (z : State 3) : ℝ :=
  31 * ‖Join.act proposed z‖ + ‖Join.act Join.Later.data.total z‖

def allowance : ℝ := 747/10^22

namespace Gauge
def slope (a : ℝ) : ℝ := 755/10^32 + 138/10^10*a
def first (a : ℝ) : ℝ → ℝ := affine (a + 1/10^36) (slope a)
def top (a : ℝ) : ℝ := a + 1/10^36 + earlyTime * slope a

theorem first_ok {a : ℝ} (ha : a ∈ Icc (0:ℝ) (245/10^23)) :
    Envelope (first a) earlyTime := by
  apply tightRate.linear (R := top a)
  · linarith only [ha.1]
  · unfold slope
    linarith only [ha.1]
  · exact le_rfl
  · norm_num [top,slope,ceiling,earlyTime]
    constructor <;> linarith only [ha.1,ha.2]
  · have square := mul_le_mul_of_nonneg_right ha.2 ha.1
    norm_num [tightCost,charge,tightReach,Budget.resize,budget,Budget.joinError,stateUnit,
      matrixUnit,top,earlyTime,slope]
    linarith only [ha.1,ha.2,square]

theorem ok {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (pay : 31*a + b ≤ allowance) :
    SS9Wide.Plan (first a) Tight.last.radius a b := by
  unfold allowance at pay
  have cap : a ≤ 245/10^23 := by linarith only [hb,pay]
  refine ⟨first_ok ⟨ha,cap⟩,Tight.last_ok,?_,?_⟩
  · norm_num [entry,stateUnit,first,affine]
    linarith only [cap]
  · norm_num [handoff,stateUnit,first,affine,slope,Tight.last,Barrier.radius,earlyTime]
    linarith only [ha,pay]

end Gauge

variable {m n : ℕ} {u v w z : SS9.Wide.Node}

theorem shaped (h : Part 0 19200000 n u v) (g : Part 19200000 128000000 m w z)
    (matchFrames : Interface u v w) (x₀ : State 3) (test : costOf (shift x₀) ≤ allowance) :
    Detailed x₀ 1000000 :=
  (Gauge.ok (norm_nonneg _) (norm_nonneg _) test).million h g matchFrames ⟨le_rfl,le_rfl⟩

theorem superpose {x y : State 3} : costOf (x + y) ≤ costOf x + costOf y := by
  unfold costOf
  rw [map_add,map_add]
  have te := norm_add_le (Join.act proposed x) (Join.act proposed y)
  have he := norm_add_le (Join.act Join.Later.data.total x) (Join.act Join.Later.data.total y)
  linarith only [te,he]

theorem frame_cost (c : State 3) :
    costOf (Join.act Join.Later.first c) ≤ 498 * ‖c‖ := by
  have hi := inverse_valid c
  rw [norm_sub_rev] at hi
  have fe := (norm_le_norm_sub_add _ c).trans (add_le_add hi (le_refl ‖c‖))
  have er := Join.action_error Join.Later.data_verified.norms.second c
  have ch := Join.action_bound (by norm_num) Join.Later.data_verified.norms.change c
  norm_num at ch
  have joined := (norm_le_norm_sub_add _ _).trans (add_le_add er ch)
  unfold costOf
  rw [show Join.Later.data.start = Join.Later.first by rfl] at joined
  linarith only [fe,joined,norm_nonneg c]

/-- A 54-dimensional parallelepiped in the starting frame. Its side
lengths have different physical meanings from those of the axis box. -/
theorem frame_box (h : Part 0 19200000 n u v) (g : Part 19200000 128000000 m w z)
    (matchFrames : Interface u v w) (c : State 3) (box : ‖c‖ ≤ 15/10^23) :
    Detailed (initial + scale 32 (Join.act Join.Later.first c)) 1000000 := by
  apply shaped h g matchFrames
  have eq (a : State 3) : shift (initial + scale 32 a) = a := by
    simp [shift,scale,smul_smul]
  rw [eq]
  exact (frame_cost c).trans ((mul_le_mul_of_nonneg_left box (by norm_num)).trans
    (by norm_num [allowance]))

end SS9Wide
end
end
