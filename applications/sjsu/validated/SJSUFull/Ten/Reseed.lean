/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SJSUFull.Ten.Rates
public import SJSUFull.Ten.Orbit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
Project the central point into the frame at any chosen quarter-year
time. Use the same error bound for each of the two new directions.
-/
public section
noncomputable section
namespace SJSUReplay.Ten.Windows
open SJSUAnalysis SJSUShift SJSUAnalysis.PlanarModel
open SJSUShift.Sparse (sum index first next)
open SJSULong (VariableChain)

variable {a : Series} {n i k : ℕ} {rev : Bool}

@[expose] def precise := sum false 0 (1/10^21) (7/10^29) (9/10^26)
@[expose] def envelope (r : Bool) (k : ℕ) := sum r k (315/10^19) (7/10^24) (13/10^25)
@[expose] def beginAt : ℝ := 1/10^20 + L*(28/10^26)

theorem trajectory (h : Ready a rev 40000000) :
    VariableChain (newton (l^2) c) 40000000 (values a) (jets a) (fun _ ↦ 6) (fun _ ↦ L)
      precise E D 1 U V := by
  refine ⟨fun i hi => control (h.good i hi),fun _ => h.check,fun _ => h.join,?_,?_⟩
  · intro j hj
    have hh : precise j ≤ 1/10^20 := (central.bound false 0 hj.le).2
    linarith only [hh]
  intro j hj
  have eq := central.cost (b := 6) (c := L) ⟨by norm_num,by norm_num [wide]⟩
    (by norm_num [SJSUShift.factor,L]) (central.bound false 0 hj.le) j
  unfold precise
  rw [next,show index false 0 j = j by simp [index]]
  exact add_le_add le_rfl eq

theorem plan (r : Bool) (k : ℕ) :
    Plan 4000000 E D 1 L (fun i ↦ U (index r k i)) (fun i ↦ V (index r k i))
      (envelope r k) := by
  refine ⟨fun j hj ↦ ?_,fun j hj ↦ ?_⟩
  · exact (mul_le_mul_of_nonneg_left (localEstimate.bound r k hj).2
      (by norm_num [wide])).trans localEstimate.small
  unfold envelope
  rw [next]
  exact add_le_add le_rfl (localEstimate.cost ⟨by norm_num [wide],le_rfl⟩ le_rfl
    (localEstimate.bound r k hj.le) (index r k j))

theorem both (k : ℕ) :
    Plans 4000000 k E D 1 L U V (envelope false k) (envelope true k) beginAt := by
  refine ⟨plan false k,plan true k,?_,?_⟩
  · rw [envelope,first]
    norm_num [beginAt,L]
  rw [envelope,first]
  by_cases h : (k-1+1)%10000 = 0 <;>
    norm_num [beginAt,L,SJSUShift.factor,U,V,fee,h]

end SJSUReplay.Ten.Windows
end
