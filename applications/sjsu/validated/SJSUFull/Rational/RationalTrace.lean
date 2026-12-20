/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Rational.RationalObservation
public import SJSUFull.Analysis.Recorded
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! A rational input condition for the trajectory theorem. The trace is indexed
by natural numbers, and all checks use bounded ranges of these indices. -/
public section
noncomputable section
namespace SJSURational
open SJSUAnalysis SJSUAnalysis.Orbital

variable {S T : Type} {d N k start cap : ℕ} {a : Limits} {m u v : ℚ}
variable {c : Ratios} {κ L : ℝ} {μ : Fin 3 → ℝ} {r : Fin 3 → Reading}
variable {fmt : RecordFormat S T} {rows : List T} {z : Point d} {x : State d}

structure Trace (d : ℕ) where
  vertex : ℕ → Corner d
  step : ℕ → Local d
  sample : ℕ → Fin 3 → Sample

variable {τ : Trace d}

@[expose] def seen (τ : Trace d) (i : ℕ) := readCorner (τ.vertex i)
@[expose] def paths (τ : Trace d) (i : ℕ) := stepPath (τ.step i).q (τ.step i).y
@[expose] def bNorm (τ : Trace d) (i : ℕ) := ((τ.vertex i).b:ℝ)/2^104
@[expose] def cNorm (τ : Trace d) (i : ℕ) := recordC (τ.vertex i).p

@[expose] def Covered (fmt : RecordFormat S T) (τ : Trace d) (N : ℕ) :
    ℕ → List T → Prop
  | k, [] => k = N
  | k, row::rest =>
    (∀ i, i < 10000 → (τ.vertex (k+i)).b ≤ (fmt.frame row+1)*2^56 ∧
      (τ.vertex (k+i+1)).p ≤ fmt.inv row) ∧ Covered fmt τ N (k+10000) rest

theorem monotoneC {a b : ℕ} (h : a ≤ b) : recordC a ≤ recordC b := by
  unfold recordC
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h) (by norm_num)) (by norm_num)

theorem Covered.covers (h : Covered fmt τ N k rows) :
    fmt.Covers (bNorm τ) (cNorm τ) N k rows := by
  induction rows generalizing k with
  | nil => exact h
  | cons t ts ih =>
    rw [Covered] at h
    rw [RecordFormat.Covers]
    refine ⟨?_,ih h.2⟩
    intro i hi
    have hh := h.1 i hi
    refine ⟨?_,monotoneC hh.2⟩
    have hb : ((τ.vertex (k+i)).b:ℝ) ≤ ((fmt.frame t:ℝ)+1)*2^56 := by exact_mod_cast hh.1
    rw [bNorm,recordB,show (2:ℝ)^104 = 2^56 * 2^48 by norm_num,← div_div]
    exact div_le_div_of_nonneg_right ((div_le_iff₀ (by norm_num)).mpr hb) (by norm_num)

structure TraceTests (fmt : RecordFormat S T) (rows : List T) (r : Fin 3 → Reading)
    (N start cap : ℕ) (u v : ℚ) (a : Limits) (m : ℚ) (c : Ratios) (z : Point d)
    (τ : Trace d) : Prop where
  initial : (τ.vertex 0).z = z
  bMax : ∀ i, i ≤ N → (τ.vertex i).b ≤ 6*2^104
  pMax : ∀ i, i ≤ N → (τ.vertex i).p ≤ cap*2^32
  first : (τ.vertex 0).p ≤ start
  coverage : Covered fmt τ N 0 rows
  inverses : ∀ i, i ≤ N → FrameCheck (τ.vertex i)
  elements : ∀ i, i ≤ N → ∀ j, Observed (r j) (τ.vertex i).z j (nominal m c j) (τ.sample i j)
  intervals : ∀ i, i < N → PathCheck a m c (τ.step i)
  joins : ∀ i, i < N → JoinCheck (τ.step i) (τ.vertex i) (τ.vertex (i+1)) u v

namespace TraceTests
variable (h : TraceTests fmt rows r N start cap u v a m c z τ)
include h

theorem evidence (ok : Basics a m κ) (hx : ‖x - readPoint z‖ ≤ (u:ℝ))
    (hu : 0 ≤ u) (hv : 0 ≤ v) (pc : cap ≤ 11000000000) (bound : 1001/1000*(cap:ℝ) ≤ L) :
    RecordedPass fmt rows start κ (ratios c) x N (seen τ) (paths τ) (realLimits a)
      (bNorm τ) (cNorm τ) L (frameUnit d v) u := by
  constructor
  · intro i
    unfold bNorm
    positivity
  · intro i
    unfold cNorm recordC
    positivity
  · intro i hi
    rw [bNorm,div_le_iff₀ (by positivity)]
    exact_mod_cast h.bMax i hi
  · intro i hi
    have hh := monotoneC (h.pMax i hi)
    apply hh.trans
    unfold recordC
    simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    rw [← mul_assoc,mul_div_cancel_right₀ _ (by positivity)]
    exact bound
  · exact monotoneC h.first
  · exact h.coverage.covers
  · intro i hi
    refine ⟨((τ.vertex i).p:ℝ)/2^32,by positivity,?_,?_,(h.inverses i hi).rounded⟩
    · rw [div_le_iff₀ (by positivity)]
      exact_mod_cast (h.pMax i hi).trans (Nat.mul_le_mul_right _ pc)
    rw [cNorm,recordC,mul_div_assoc]
  · intro i hi
    exact ⟨_,(h.intervals i hi).sound ok⟩
  · exact fun i hi ↦ (h.joins i hi).sound hu hv κ (ratios c)
  change ‖x-readPoint (τ.vertex 0).z‖ ≤ _
  rw [h.initial]
  exact hx

theorem readings (ok : Basics a m κ) (hm : MassTest κ μ (ratios c) (realLimits a))
    (small : a.mass ≤ 1/10^40) :
    VertexReadings κ μ r N (seen τ) := by
  intro i hi j
  have hh := h.elements i hi j
  exact ⟨_,_,hh.real (closeGM ok hm small j),hh.inverseGrid.contains,hh.squareGrid.contains⟩
end TraceTests

@[expose] def reversePoint (z : Point d) : Point d :=
  fun i ↦ if i.1 = 0 then z i else -z i

theorem reverse_read (z : Point d) : readPoint (reversePoint z) = flip (readPoint z) := by
  apply Prod.ext
  · rfl
  funext i a
  exact Rat.cast_neg _

end SJSURational
end
