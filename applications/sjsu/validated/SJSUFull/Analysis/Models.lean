/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Analysis.Solar
public import SJSUFull.Analysis.Tolerances
public import SJSUFull.Analysis.Flat
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! Solar scales and mass parameters, including the dyadic mass approximations. -/

public section
noncomputable section
namespace SJSUAnalysis
open Set Orbital Canonical

theorem solarMassTest {l : ℝ} {a : Tolerances} {c m : Fin 3 → ℝ}
    (h : SolarData (l^2) c)
    (approx : ∀ i, m i ∈ Icc (0:ℝ) (1/1000))
    (near : ∀ i, |c i - m i| ≤ a.mass) : MassTest (l^2) c m a :=
  ⟨⟨h.gravity.1,h.gravity.2.trans (by norm_num)⟩,
    fun i ↦ ⟨(h.masses i).1,(h.masses i).2.trans (mass_max i)⟩,approx,near⟩

theorem massScaling {l : ℝ} {c : Fin 3 → ℝ} (hl : 0 < l)
    (hc : ∀ i, 0 < c i) : Scaling l (c 0) (fun i ↦ c i/c 0) c :=
  ⟨hl,hc 0,fun i ↦ div_pos (hc i) (hc 0),
    fun i ↦ (mul_div_cancel₀ (c i) (hc 0).ne').symm⟩

namespace PlanarModel

@[expose] def l := 2 * Real.pi
@[expose] def c : Fin 3 → ℝ := three (200/209471) (2/6997) (50/1145149)
@[expose] def μ := c 0
@[expose] def ν (i : Fin 3) := c i / μ

@[expose] def m : Fin 3 → ℝ := three
  (1395421454359699355236462166807131316178308733/2^160)
  (417750932494184055510557333919189086653117777/2^160)
  (63812728183446124399693176727058357456362995/2^160)

theorem l_bounds : l ∈ Icc (628/100:ℝ) (63/10) := by
  constructor <;> unfold l <;> linarith [Real.pi_gt_d2,Real.pi_lt_d2]

theorem scaling : Scaling l μ ν c := by
  apply massScaling (lt_of_lt_of_le (by norm_num) l_bounds.1)
  intro i
  fin_cases i <;> norm_num [c,three]

theorem solar : SolarData (l^2) c := by
  constructor
  · constructor <;> nlinarith [l_bounds.1,l_bounds.2]
  · intro i
    fin_cases i <;> norm_num [c,massCap,three]

theorem masses : MassTest (l^2) c m planarTolerance := by
  apply solarMassTest solar <;> intro i <;> fin_cases i <;>
    norm_num [m,c,three,planarTolerance,abs_le]

theorem tenMasses : MassTest (l^2) c m tenMillionTolerance :=
  ⟨masses.gm,masses.exact,masses.approx,masses.close⟩

end PlanarModel

namespace SpatialModel

@[expose] def κ : ℝ := 4895035031163198874578606720/123997369474472183860717009
@[expose] def l := Real.sqrt κ
@[expose] def c : Fin 3 → ℝ := three (126712764100000/132712440041279419)
  (37940584841800/132712440041279419) (5794556400000/132712440041279419)
@[expose] def μ := c 0
@[expose] def ν (i : Fin 3) := c i / μ

@[expose] def m : Fin 3 → ℝ := three
  (1395429939689692375098744099844145043428133380/2^160)
  (417822374830387199503735316060112330681688918/2^160)
  (63812809587195493639773171483630587645943146/2^160)

theorem l_sq : l^2 = κ := Real.sq_sqrt (by norm_num [κ])

theorem scaling : Scaling l μ ν c := by
  apply massScaling
  · exact Real.sqrt_pos_of_pos (by norm_num [κ])
  · intro i
    fin_cases i <;> norm_num [c,three]

theorem solar : SolarData (l^2) c := by
  constructor
  · rw [l_sq]
    norm_num [κ]
  · intro i
    fin_cases i <;> norm_num [c,massCap,three]

theorem masses : MassTest (l^2) c m spatialTolerance := by
  apply solarMassTest solar <;> intro i <;> fin_cases i <;>
    norm_num [m,c,three,spatialTolerance,abs_le]

end SpatialModel

end SJSUAnalysis
end
