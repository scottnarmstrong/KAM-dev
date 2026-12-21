/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Long.Observed
import Mathlib.Tactic.NormNum

/-!
The weight of a block depends on a frame bound at the left of each step
and a proposed inverse bound at its right. The format is the same as for
the shorter run. Here a collection can reuse a pair for adjacent blocks.
-/

public section
noncomputable section
namespace SJSULong.Observed
open SJSUAnalysis SJSUAnalysis.Orbital SJSUAnalysis.Canonical SJSUAnalysis.PlanarModel
open SJSURational

structure Row where
  frame : ℕ
  inverse : ℕ

@[expose] def add (s : ℕ) (r : Row) : ℕ := s + r.inverse * (r.frame+1)^2

@[expose] def fmt : RecordFormat ℕ Row :=
  ⟨add,id,Row.frame,Row.inverse,fun _ _ ↦ rfl⟩

structure Record where
  rows : List Row
  start : ℕ
  weight : ℕ

@[expose] def radius (r : Record) (ρ : ℝ) :=
  recordC r.start * (ρ+1/2^160)

@[expose] def fitsCosts (r : Record) (ρ : ℝ) : Prop :=
  Costs 40000000 120000000 (2/10^36) (2/10^18) 1 (2*(1/2^160)) (24/2^96)
    (radius r ρ) (recordZ r.weight)

structure Sufficient (r : Record) (ρ : ℝ) : Prop where
  total : r.rows.foldl add 0 = r.weight
  fits : fitsCosts r ρ
  positive : 0 ≤ ρ

@[expose] def Check (r : Record) (z : Point 2) (τ : Trace 2) : Prop :=
  TraceTests fmt r.rows windows 40000000 r.start 110000000 (1/2^160) (1/2^96)
    Ten.limits Ten.primary Ten.coeff z τ

@[expose] def Test (p q : Record) : Prop :=
  ∃ τ τ' : Trace 2, Check p Ten.epoch τ ∧ Check q (reversePoint Ten.epoch) τ'

@[expose] def Measured (r : Record) (x : State 2) (ρ : ℝ) (τ : Trace 2) :=
  MeasuredPass (l^2) (ratios Ten.coeff) x 40000000 (seen τ) (paths τ)
    tenMillionTolerance (bNorm τ) (cNorm τ) 120000000 (2/10^36) (2/10^18) 1
    (24/2^96) (radius r ρ) ρ (1/2^160) (recordZ r.weight)

theorem measured {r : Record} {ρ : ℝ} {x : State 2} {z : Point 2} {τ : Trace 2}
    (hs : Sufficient r ρ) (test : Check r z τ) (hx : ‖x - readPoint z‖ ≤ 1/2^160) :
    Measured r x ρ τ ∧ VertexReadings (l^2) c windows 40000000 (seen τ) := by
  unfold Check at test
  have hp := test.evidence Ten.close (x := x) (L := 120000000) (by simpa using hx)
    (by norm_num) (by norm_num) (by decide) (by norm_num)
  rw [Ten.tolerance] at hp
  refine ⟨?_,test.readings Ten.close Ten.gravitation (by norm_num [Ten.limits])⟩
  have ok : RecordedPass fmt r.rows r.start (l^2) (ratios Ten.coeff) x 40000000
      (seen τ) (paths τ) tenMillionTolerance (bNorm τ) (cNorm τ)
      120000000 (24/2^96) (1/2^160) := by
    norm_num [frameUnit] at hp ⊢
    exact hp
  exact ok.measured (empty := 0) (final := r.weight) rfl hs.total hs.fits
    hs.positive (by norm_num)

end SJSULong.Observed
end
