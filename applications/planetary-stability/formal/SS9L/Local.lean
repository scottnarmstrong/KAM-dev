/-
Copyright (c) 2026. All rights reserved.
-/
module
public import SS9L.Unbased
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# An interval started at a specified checkpoint

Time starts at zero at that checkpoint. The theorem makes no claim that
the actual trajectory of the original initial data reaches the checkpoint.
-/
@[expose] public section
noncomputable section
namespace SS9L
open SS9 SS9.Wide SS9.Coeff SS9.Bands SS9.Million Set

def localInitial (v : Node) : State 3 := scale 32 (readPoint v.point)

theorem Slice.from_checkpoint {v w : Node} {start stop n : ℕ} {test : Evaluation}
    (h : Slice test start stop n v w) (ok : NextCorrect test)
    (cap : stop - start ≤ 19200000) (x₀ : State 3)
    (box : ‖x₀ - localInitial v‖ ≤ 1/10^32) :
    Motion x₀ ((↑(stop - start) : ℝ) / 128) := by
  obtain ⟨r,q⟩ := (h.path ok).section_exists
  have finish : q.mesh.time n = 32 * ((↑(stop - start) : ℝ) / 128) := by
    rw [q.end_time,Nat.cast_mul,Nat.cast_ofNat]
    ring
  have endtime : q.mesh.time n ≤ 32 * 150000 := by
    rw [finish]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < 128)]
    norm_num
    exact_mod_cast (show stop ≤ 19200000 + start by omega)
  have pay : budget.C * (1/10^32 + stateUnit) + q.mesh.time n * budget.rate ≤ budget.R :=
    (add_le_add_right (mul_le_mul_of_nonneg_right endtime
      (Budget.rate_nonneg admissible)) _).trans cost
  have center : ‖readPoint v.point - (q.mesh.node 0).center‖ ≤ stateUnit := by
    rw [q.center_at (Nat.zero_le _),q.first]
    norm_num [stateUnit]
  have entry : ‖scale (1/32) x₀ - readPoint v.point‖ ≤ 1/10^32 := by
    have H := (scale_shrinks x₀ _).trans box
    rw [show scale (1/32) (localInitial v) = readPoint v.point by
      simp [localInitial,scale,smul_smul]] at H
    exact H
  obtain ⟨x,hx,dx,ux,ax,_,tube⟩ :=
    confined_orbit Data.parameters q.leg.checked q.leg.clear admissible pay center entry
  exact physical finish hx dx ux ax (q.leg.within (δ := budget.reach) tube
    (by norm_num [budget,Budget.reach,stateUnit]))

end SS9L
end
end
