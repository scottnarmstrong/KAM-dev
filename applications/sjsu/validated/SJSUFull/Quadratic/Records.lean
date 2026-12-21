/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Quadratic.Schedule
public import SJSUFull.Quadratic.Witness

/-!
Numerical input after the reductions of the block table. No input
radii, intermediate or final, are required from a trajectory checker.
-/

public section
noncomputable section
namespace SJSUQuadratic.Finite
open SJSUAnalysis SJSUAnalysis.Orbital SJSUAnalysis.PlanarRecords
open SJSURational SJSURational.Planar

structure Records where
  node : ℕ → Node
  path : ℕ → Local 2
  table : ℕ → Table
  terms : ℕ → ChartEntry Terms
  sample : ℕ → Fin 3 → Sample

namespace Records

@[expose] def witness (a : Records) (rows : List Block) (r : ℚ) : Witness :=
  ⟨a.node,a.path,a.table,a.terms,a.sample,Schedule.radius rows r,Schedule.cap rows⟩

structure Pass (a : Records) (rows : List Block) : Prop where
  controls : ∀ i, i ≤ 4000000 → (a.node i).Test
  paths : ∀ i, i < 4000000 → Segment (a.path i) (a.table i) (a.terms i)
  joins : ∀ i, i < 4000000 → Link (a.node i) (a.node (i+1)) (a.path i) (a.table i)
  bounds : Schedule.covers a.node rows 0
  observe : ∀ i, i ≤ 4000000 → ∀ j,
    Observed (readings j) (a.node i).point.z j (SJSURational.nominal primary coeff j)
      (a.sample i j)

theorem Pass.tests {a : Records} {rows : List Block} {r : ℚ}
    (h : a.Pass rows) (hs : Schedule.check rows 0 r = true) :
    (a.witness rows r).Tests := by
  have hc (i : ℕ) (hi : i < 4000000) :
      Schedule.Paid (a.node i) (a.node (i+1))
        (Schedule.radius rows r i) (Schedule.radius rows r (i+1)) (Schedule.cap rows i) := by
    simpa only [Nat.zero_add] using
      Schedule.charges hs h.bounds h.controls (i := i) (by rwa [Nat.zero_add])
  refine ⟨h.controls,h.paths,h.joins,fun i hi ↦ (hc i hi).step,?_,h.observe⟩
  intro i hi
  cases i with
  | zero => exact (hc 0 (by decide)).left
  | succ k => exact (hc k hi).right

end Records
end SJSUQuadratic.Finite
end
