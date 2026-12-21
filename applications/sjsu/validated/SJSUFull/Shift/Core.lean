/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Shift.Estimate
public import SJSUFull.Shift.Windows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
For sparse restarts we use a tighter comparison along the exact central
orbit. Only its initial rounding error needs to be propagated.
-/

public section
noncomputable section
namespace SJSUShift.Sparse
open SJSUAnalysis SJSUAnalysis.Orbital SJSULong

variable {d T n i : ℕ} {κ Q ρ R u a p : ℝ} {c : Fin 3 → ℝ}
variable {v : ℕ → Vertex (Configuration d)} {j : ℕ → Jet (Configuration d)}
variable {marg : Fin 3 → Margins} {z : State d}

@[expose] def centralRadius := sum false 0 (1/10^19) (7/10^26) (4/10^22)

theorem trajectory (h : Mesh (newton κ c) (4*T) v j E D Q L state matrix)
    (ht : 4*T ≤ 4000000) (hq : Q ∈ Set.Icc (0:ℝ) 2) :
    VariableChain (newton κ c) (4*T) v j (fun _ ↦ 6) (fun _ ↦ L)
      centralRadius E D Q state matrix := by
  refine ⟨h.control,h.valid,h.join,fun i hi ↦ ?_,fun i hi ↦ ?_⟩
  · have hh : centralRadius i ≤ 1/10^18 :=
      (central.bound false 0 (hi.le.trans ht)).2
    linarith only [hh]
  · have eq := monotone (b := 6) (c := L) ⟨by norm_num,by norm_num [wide]⟩
      ⟨by norm_num [L],by norm_num [factor,L]⟩ hq
      (central.bound false 0 (hi.le.trans ht)) i
    unfold centralRadius
    rw [next]
    have index0 : index false 0 i = i := by simp [index]
    rw [index0]
    exact add_le_add le_rfl (eq.trans (central.cost.cost i))

theorem patches (h : Mesh (newton κ c) (4*T) v j E D Q L state matrix)
    (ht : 4*T ≤ 4000000) (hn : 0 < n) (span : n ≤ 400000)
    (param : Choice Q ρ R u a p) (clear : Clear (4*T) j)
    (init : ‖z - (v 0).center‖ ≤ 1/2^160) (hp : Physical κ c)
    (hm : Sufficient c marg) (hb : ∀ i, Allowed (results marg i))
    (hv : AtVertices κ c (nodes marg) (4*T) v) :
    Patches κ c z T n ρ (results marg) := by
  intro x ini dx k hk y hy
  have tr := trajectory h ht ⟨param.estimate.q,param.upper⟩
  have c0 := h.control 0 (Nat.zero_le _)
  have s0 : Inside (v 0) z (centralRadius 0) := by
    apply c0.start
    rw [centralRadius,first]
    exact (mul_le_mul_of_nonneg_left init c0.C_nonneg).trans (by norm_num [L])
  obtain ⟨w,hw,hh⟩ := tr.vertex s0 hk.center ini (dx.restrict (years_mono hk.center))
  have small := hw.trans (central.bound false 0 (hk.center.trans ht)).2
  have beginAt : Inside (v k) y (input ρ) := by
    refine (h.control k hk.center).recenter small ?_ le_rfl
    rw [← hh]
    simpa only [sub_sub_sub_cancel_right] using hy
  exact stable_inside h jumps (param.both k span) hn clear hk beginAt hp hm hb hv

end SJSUShift.Sparse
end
