/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Replay.Series
public import SJSUFull.Polynomial.PackedRecords
import Mathlib.Tactic.FinCases

/-! Interpretation of the finite input as witnesses for the published tests. -/

public section
namespace SJSUReplay

theorem all2_true {f : Axis → Bool} (h : all2 f = true) : ∀ i, f i = true := by
  rw [all2,Bool.and_eq_true] at h
  intro i
  fin_cases i
  exact h.1
  exact h.2

theorem all3_true {f : Body → Bool} (h : all3 f = true) : ∀ i, f i = true := by
  rw [all3,Bool.and_eq_true,Bool.and_eq_true] at h
  intro i
  fin_cases i
  exact h.1.1
  exact h.1.2
  exact h.2

theorem all12_true {f : Slot → Bool} (h : all12 f = true) : ∀ i, f i = true := by
  intro ⟨r,i,a⟩
  exact all2_true (all3_true (all2_true h r) i) a

theorem two_eq {α : Type} (f : Axis → α) : (tab2 f).get = f := by
  funext i
  fin_cases i <;> rfl

theorem three_eq {α : Type} (f : Body → α) : (tab3 f).get = f := by
  funext i
  fin_cases i <;> rfl

theorem epoch_eq : epoch = SJSUPacked.Epoch.beginning.z := by rfl

theorem initial_eq :
    initial true = SJSUPacked.reversePoint SJSUPacked.Epoch.beginning.z := by rfl

@[expose] def Reading.read (r : Reading) : SJSUPacked.Sample := ⟨r.w,r.a,r.e⟩
@[expose] def Vertex.read (v : Vertex) : SJSUPacked.Corner := ⟨v.z,v.f⟩
@[expose] def Edge.read (r : Edge) : SJSUPacked.Aux := ⟨r.w,r.j⟩

@[expose] def Jet.family (d : Jet) : SJSUPacked.Family :=
  ⟨fun i => (d.sun i).read,fun i k => (d.pair i k).read⟩

@[expose] def Jet.squares (d : Jet) : SJSUPacked.SumTest.Squares :=
  ⟨fun i => (d.sun i).s,fun i k => (d.pair i k).s⟩

@[expose] def Jet.data (d : Jet) : SJSUPacked.Data := ⟨d.x,d.y,d.family⟩

@[expose] def Series.trace (a : Series) : SJSUPacked.Trace where
  vertex := fun j => (a.node j).read
  step := fun j => (a.jet j).data
  inverse := fun j => (a.node j).inv
  sample := fun j i => ((a.node j).obs i).read
  frameCap := fun j => (a.node j).b
  inverseCap := fun j => (a.node j).p

end SJSUReplay
