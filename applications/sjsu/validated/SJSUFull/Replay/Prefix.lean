/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Replay.RowIndex
public import SJSUFull.Polynomial.HalfYear
/-! Each step and each observation of a successfully checked prefix. -/

public section
noncomputable section
namespace SJSUReplay.Method
open SJSUAnalysis SJSUAnalysis.PlanarModel SJSUAnalysis.PlanarRecords
open SJSUAnalysis.Orbital SJSUPacked

variable {α : Type} {mth : Method α} {x y : α} {n : Nat} {rev : Bool}

theorem Prefix.entry (h : mth.Prefix rev n x) :
    (mth.view x).z = initial rev := by
  have hh := h.first
  simp only [starts,Bool.and_eq_true] at hh
  funext i
  exact of_decide_eq_true (all12_true hh.2 i)

theorem Prefix.nodes (h : mth.Prefix rev n x) (i : Nat) (hi : i ≤ n) :
    ((mth.series x).node i).Good := by
  cases i with
  | zero =>
    have hh := h.first
    simp only [starts,Bool.and_eq_true] at hh
    exact vertex_pass hh.1.1
  | succ i =>
    have hh := h.at_step i hi
    simp only [accept,Bool.and_eq_true] at hh
    exact vertex_pass hh.1.2

theorem Prefix.intervals (h : mth.Prefix rev n x) (i : Nat) (hi : i < n) :
    EitherStep ((mth.series x).jet i).data ((mth.series x).node i).read
      ((mth.series x).node (i+1)).read := by
  have hh := h.at_step i hi
  rw [accept,Bool.and_eq_true] at hh
  exact interval_pass hh.2

theorem Prefix.observations (h : mth.Prefix rev n x) :
    VertexReadings (l^2) c readings n (seen (mth.series x).trace) :=
  Observed.readings fun i hi k => ⟨_,(h.nodes i hi).obs k⟩

end SJSUReplay.Method
end
