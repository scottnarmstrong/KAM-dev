/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Polynomial.EpochElements
public import SJSUFull.Polynomial.PreviousElements
import Mathlib.Tactic.NormNum

/-! A closed two-sided half-year theorem with the same observable
bounds as the longer conditional statement. -/
public section
noncomputable section
namespace SJSUPacked
open SJSUAnalysis SJSUAnalysis.PlanarModel SJSUAnalysis.PlanarRecords SJSUAnalysis.Orbital

theorem single {u v : Corner} {q : Data}
    (h : StepTest q u v) (hu : AtVertex u) (hv : AtVertex v) :
    ProofData 1 (fun _ ↦ q) (ends u v) := by
  constructor
  · intro i _
    unfold ends
    split <;> assumption
  intro i hi
  rw [show i = 0 by omega]
  exact h

theorem paired {x₀ : Phase} (hx : ‖x₀-center‖ ≤ 1/10^22) :
    Enclosed (l^2) c x₀ (years 1) 1 Epoch.vertices Previous.vertices := by
  have hp := single Epoch.step Epoch.startMatrix Epoch.endMatrix
  have hn := single Previous.step Previous.startMatrix Previous.endMatrix
  apply quarterParams.passes (by decide) masses planarAdmissible (planarRegime masses.gravity
    masses.exact) millionTest (by norm_num) (hp.pass ?_) (hn.pass ?_) hx
  · change ‖center-readPoint Epoch.beginning.z 160‖ ≤ _
    rw [Epoch.initialState]
    exact initial
  change ‖SJSUAnalysis.flip center-readPoint Previous.beginning.z 160‖ ≤ _
  rw [Previous.initialState,flip_dist]
  exact initial

theorem halfYear {x₀ : Phase} (hx : ‖x₀-center‖ ≤ 1/10^22) :
    Stable (l^2) c x₀ (-(1/4)) (1/4) bands := by
  rw [show (1:ℝ)/4 = years 1 by norm_num [years]]
  exact stable (paired hx) (by decide) solar.physical (solar.sufficient adequate) finalAllowed
    (Epoch.observations.nodes (by decide) solar.physical bandsFit)
    (Previous.observations.nodes (by decide) solar.physical bandsFit)

theorem halfYearExact : Stable (l^2) c center (-(1/4)) (1/4) bands :=
  halfYear (by rw [sub_self,norm_zero]; norm_num)

end SJSUPacked
end
