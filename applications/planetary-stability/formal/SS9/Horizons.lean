/-
Copyright (c) 2026. All rights reserved.
-/
module
public import SS9.BarrierMesh
public import SS9.LongDesign
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Uniform local tests sufficient for one and ten million years

Closed comparison theorems use an increasing radius. All statements about
orbits at these lengths require as yet unverified tests on a complete mesh.
-/

@[expose] public section
noncomputable section
namespace SS9.Horizons
open Set Data

def point : Barrier := ⟨651/10^23,13/10^22,31/10^9,4750000000000⟩
def mean : Barrier := ⟨65/10^22,845/10^25,31/10^9,4750000000000⟩
def long : Barrier := ⟨325/10^24,845/10^25,31/10^10,9500000000000⟩

/-- Pointwise error bounds, with tighter primitive tests at each step. -/
def meanBudget : Budget := {longBudget with C := 1000000000}

theorem point_fits : point.Fits (32*1000000) (82/10^20) := by
  constructor <;> norm_num [point,Barrier.radius]

theorem mean_fits : mean.Fits (32*1000000) (82/10^20) := by
  constructor <;> norm_num [mean,Barrier.radius]

theorem long_fits : long.Fits (32*10000000) (41/10^21) := by
  constructor <;> norm_num [long,Barrier.radius]

theorem point_entry :
    millionBudget.C * (52/10^31 + stateUnit) ≤ point.a - point.d := by
  norm_num [point,millionBudget,stateUnit]

theorem mean_entry :
    meanBudget.C * (64/10^31 + stateUnit) ≤ mean.a - mean.d := by
  norm_num [mean,meanBudget,longBudget,stateUnit]

theorem long_entry :
    longBudget.C * (12/10^32 + stateUnit) ≤ long.a - long.d := by
  norm_num [long,longBudget,stateUnit]

theorem point_rate : point.Governs millionBudget millionBudget.ε millionBudget.D (82/10^20) := by
  constructor
  · rintro r ⟨hr,top⟩
    constructor <;> norm_num [Budget.resize,millionBudget,Budget.reach,stateUnit]
      <;> linarith
  · rintro r ⟨hr,_⟩
    norm_num [Budget.resize,millionBudget,Budget.meanRate,Budget.reach,
      Budget.joinError,point,stateUnit,matrixUnit]
    linarith only [hr, sq_nonneg r]

theorem mean_rate : mean.Governs meanBudget (8/10^42) (6/10^19) (82/10^20) := by
  constructor
  · rintro r ⟨hr,top⟩
    constructor <;> norm_num [Budget.resize,meanBudget,longBudget,Budget.reach,stateUnit]
      <;> linarith
  · rintro r ⟨hr,_⟩
    norm_num [Budget.resize,meanBudget,longBudget,Budget.meanRate,Budget.reach,
      Budget.joinError,mean,stateUnit,matrixUnit]
    linarith only [hr, sq_nonneg r]

theorem long_rate : long.Governs longBudget (8/10^42) (6/10^19) (41/10^21) := by
  constructor
  · rintro r ⟨hr,top⟩
    constructor <;> norm_num [Budget.resize,longBudget,Budget.reach,stateUnit]
      <;> linarith
  · rintro r ⟨hr,_⟩
    norm_num [Budget.resize,longBudget,Budget.meanRate,Budget.reach,
      Budget.joinError,long,stateUnit,matrixUnit]
    linarith only [hr, sq_nonneg r]

theorem point_position : (millionBudget.resize (82/10^20)).reach ≤ 55/10^19 := by
  norm_num [Budget.resize,millionBudget,Budget.reach,stateUnit]

theorem mean_position : (meanBudget.resize (82/10^20)).reach ≤ 55/10^19 := by
  norm_num [Budget.resize,meanBudget,longBudget,Budget.reach,stateUnit]

theorem long_position : (longBudget.resize (41/10^21)).reach ≤ 28/10^20 := by
  norm_num [Budget.resize,longBudget,Budget.reach,stateUnit]

end SS9.Horizons
end
end
