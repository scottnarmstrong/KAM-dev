/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Polynomial.EpochProof
public import SJSUFull.Polynomial.ObservationProbe
public import SJSUFull.Analysis.PlanarBands
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-! Calibration against the reported bands for one verified quarter-year. -/
public section
noncomputable section
namespace SJSUPacked.Epoch
open SJSUAnalysis SJSUAnalysis.PlanarModel SJSUAnalysis.PlanarRecords SJSUAnalysis.Orbital

theorem observations : VertexReadings (l^2) c readings 1 vertices := by
  apply Observed.readings (u := ends beginning terminal)
  intro j hj i
  have stepNumber : j = 0 ∨ j = 1 := by omega
  rcases stepNumber with rfl|rfl <;> fin_cases i
  · refine ⟨⟨14530222338573210820166450524,
      15227607507381164593539397825,184107764077765359847323269⟩,?_⟩
    constructor <;> (try unfold tinyI) <;> (try unfold OnGrid48) <;> decide +kernel
  · refine ⟨⟨8553362507878833782286180818,
      8323345034263901275702304339,230110673452102369217990383⟩,?_⟩
    constructor <;> (try unfold tinyI) <;> (try unfold OnGrid48) <;> decide +kernel
  · refine ⟨⟨4327380452034142189912720317,
      4109528985969884714518577871,208542599439643983359979847⟩,?_⟩
    constructor <;> (try unfold tinyI) <;> (try unfold OnGrid48) <;> decide +kernel
  · refine ⟨⟨14527668271392773669617848739,
      15227519377312624972859121888,184063122835430631942867183⟩,?_⟩
    constructor <;> (try unfold tinyI) <;> (try unfold OnGrid48) <;> decide +kernel
  · refine ⟨⟨8575618948054682844370271017,
      8324343311095065018740542677,228738087892406601319288917⟩,?_⟩
    constructor <;> (try unfold tinyI) <;> (try unfold OnGrid48) <;> decide +kernel
  · refine ⟨⟨4326466653062659144277383168,
      4109713233220630415089316590,207832137883882371588830707⟩,?_⟩
    constructor <;> (try unfold tinyI) <;> (try unfold OnGrid48) <;> decide +kernel

theorem modelBands {x₀ : Phase} (hx : ‖x₀-center‖ ≤ 1/10^22) :
    Stable (l^2) c x₀ 0 (1/4) bands := by
  have eq : (1:ℝ)/4 = years 1 := by norm_num [years]
  have h := epochEnclosure hx
  rw [eq] at h ⊢
  exact positive_stable h (by decide) solar.physical (solar.sufficient adequate) finalAllowed
    (observations.nodes (by decide) solar.physical bandsFit)

theorem exactBands : Stable (l^2) c center 0 (1/4) bands :=
  modelBands (by rw [sub_self,norm_zero]; norm_num)

end SJSUPacked.Epoch
end
