/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Analysis.PlanarBands
public import SJSUFull.Analysis.SpatialBands
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-! Six explicit distances for the four barycentric positions in AU. -/
public section
noncomputable section
namespace SJSUAnalysis.Orbital
open Set Edge

structure Floors where
  sunJ : ℝ
  sunS : ℝ
  sunU : ℝ
  js : ℝ
  ju : ℝ
  su : ℝ

variable {d : ℕ} {box : Fin 3 → Band} {f : Floors} {x : Fin 4 → Vec d}

structure Clearances (f : Floors) (box : Fin 3 → Band) : Prop where
  sunJ : f.sunJ ≤ (box 0).peri
  sunS : f.sunS ≤ (box 1).peri
  sunU : f.sunU ≤ (box 2).peri
  js : f.js ≤ (box 1).peri - (box 0).apo
  ju : f.ju ≤ (box 2).peri - (box 0).apo
  su : f.su ≤ (box 2).peri - (box 1).apo

structure Distances (f : Floors) (x : Fin 4 → Vec d) : Prop where
  sunJ : f.sunJ ≤ len (x 1 - x 0)
  sunS : f.sunS ≤ len (x 2 - x 0)
  sunU : f.sunU ≤ len (x 3 - x 0)
  js : f.js ≤ len (x 2 - x 1)
  ju : f.ju ≤ len (x 3 - x 1)
  su : f.su ≤ len (x 3 - x 2)

theorem Clearances.hold (h : Clearances f box)
    (r : ∀ i, len (x (Fin.succ i) - x 0) ∈ Icc (box i).peri (box i).apo) :
    Distances f x := by
  have pair (i j : Fin 3) : (box j).peri - (box i).apo ≤ len (x j.succ - x i.succ) := by
    have hh := len_lower (x j.succ - x 0) (x i.succ - x 0)
    rw [sub_sub_sub_cancel_right] at hh
    exact (sub_le_sub (r j).1 (r i).2).trans hh
  exact ⟨h.sunJ.trans (r 0).1,h.sunS.trans (r 1).1,h.sunU.trans (r 2).1,
    h.js.trans (pair 0 1),h.ju.trans (pair 0 2),h.su.trans (pair 1 2)⟩

@[expose] def millionFloors : Floors :=
  ⟨485784/100000,861692/100000,1775417/100000,
    306284/100000,1220009/100000,724913/100000⟩

theorem planarClearances : Clearances millionFloors PlanarRecords.bands := by
  constructor <;> norm_num [millionFloors,PlanarRecords.bands,three,PlanarRecords.asBand,
    PlanarSummary.targetJ,PlanarSummary.targetS,PlanarSummary.targetU,Band.peri,Band.apo]

theorem spatialClearances : Clearances millionFloors SpatialRecords.bands := by
  constructor <;> norm_num [millionFloors,SpatialRecords.bands,three,SpatialRecords.asBand,
    SpatialSummary.targetJ,SpatialSummary.targetS,SpatialSummary.targetU,Band.peri,Band.apo]

end SJSUAnalysis.Orbital
end
