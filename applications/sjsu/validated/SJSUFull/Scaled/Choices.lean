/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Scaled.Joins
public import SJSUFull.Long.Design

/-!
Select the ordinary or the scaled test independently at each step.
The two inputs of a join remain physical vertices. The long-interval
conclusions require every local test in both time directions.
-/

public section
noncomputable section
namespace SJSUScaled
open SJSURational SJSUAnalysis SJSUAnalysis.Orbital
open SJSUAnalysis.Canonical SJSUAnalysis.PlanarModel

variable {d n cap : ℕ} {a : Limits} {m u v : ℚ} {w : Ratios}

inductive Proposal (d : ℕ) where
  | regular (b : Local d)
  | scaled (b : Local d)

@[expose] def Proposal.convert : Proposal d → Local d
  | .regular b => b
  | .scaled b => physical b

@[expose] def Accepted (a : Limits) (m : ℚ) (w : Ratios) (p q : Corner d)
    (u v : ℚ) : Proposal d → Prop
  | .regular b => PathCheck a m w b ∧ JoinCheck b p q u v
  | .scaled b => Tests a m w b ∧ Joins b p q u v

theorem Accepted.sound {p q : Corner d} {b : Proposal d} (h : Accepted a m w p q u v b) :
    PathCheck a m w b.convert ∧ JoinCheck b.convert p q u v := by
  cases b with
  | regular => exact h
  | scaled =>
    rw [Accepted] at h
    exact ⟨h.1.sound,h.2.sound⟩

structure Input (d : ℕ) where
  vertex : ℕ → Corner d
  step : ℕ → Proposal d
  sample : ℕ → Fin 3 → Sample

@[expose] def Input.trace (x : Input d) : Trace d :=
  ⟨x.vertex,fun i => (x.step i).convert,x.sample⟩

structure Check (r : Fin 3 → Reading) (n cap : ℕ) (u v : ℚ)
    (a : Limits) (m : ℚ) (w : Ratios) (z : Point d) (x : Input d) : Prop where
  initial : (x.vertex 0).z = z
  bMax : ∀ i, i ≤ n → (x.vertex i).b ≤ 6*2^104
  pMax : ∀ i, i ≤ n → (x.vertex i).p ≤ cap*2^32
  inverses : ∀ i, i ≤ n → FrameCheck (x.vertex i)
  elements : ∀ i, i ≤ n → ∀ j, Observed (r j) (x.vertex i).z j (nominal m w j) (x.sample i j)
  intervals : ∀ i, i < n → Accepted a m w (x.vertex i) (x.vertex (i+1)) u v (x.step i)

theorem Check.sound {x : Input d} {z : Point d} {r : Fin 3 → Reading}
    (h : Check r n cap u v a m w z x) :
    UniformTests r n cap u v a m w z x.trace :=
  ⟨h.initial,h.bMax,h.pMax,h.inverses,h.elements,
    fun i hi => (h.intervals i hi).sound.1,fun i hi => (h.intervals i hi).sound.2⟩

@[expose] def run (z : Point 2) (x : Input 2) :=
  Check Long.windows 4000000000 11000000000 (1/2^224) (1/2^104)
    Billion.limits Billion.primary Billion.coeff z x

@[expose] def Complete : Prop :=
  ∃ x y, run Billion.epoch x ∧ run (reversePoint Billion.epoch) y

theorem original (h : Complete) : SJSULong.BillionTest := by
  obtain ⟨x,y,hx,hy⟩ := h
  exact ⟨x.trace,y.trace,Check.sound hx,Check.sound hy⟩

@[expose] def ordinary (x : Trace d) : Input d :=
  ⟨x.vertex,fun i => .regular (x.step i),x.sample⟩

theorem regular {x : Trace d} {z : Point d} {r : Fin 3 → Reading}
    (h : UniformTests r n cap u v a m w z x) :
    Check r n cap u v a m w z (ordinary x) :=
  ⟨h.initial,h.bMax,h.pMax,h.inverses,h.elements,
    fun i hi => And.intro (h.intervals i hi) (h.joins i hi)⟩

theorem complete_iff : Complete ↔ SJSULong.BillionTest := by
  refine ⟨original,?_⟩
  rintro ⟨x,y,hx,hy⟩
  exact ⟨ordinary x,ordinary y,regular hx,regular hy⟩

theorem billion {z : Phase 2} (h : Complete) (hx : ‖input l μ ν z-center‖ ≤ 1/10^31) :
    PlanarBridge.FourBody ν μ z (l*(-1000000000)) (l*1000000000) Long.bands
      PlanarBridge.longFloors :=
  SJSULong.billion (original h) hx

theorem billionExact (h : Complete) :
    PlanarBridge.FourBody ν μ (fromPhysical l ν c center) (l*(-1000000000)) (l*1000000000)
      Long.bands PlanarBridge.longFloors :=
  SJSULong.billionExact (original h)

end SJSUScaled
end
