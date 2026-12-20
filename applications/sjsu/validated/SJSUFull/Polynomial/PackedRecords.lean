/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Polynomial.ObservationProbe
public import SJSUFull.Polynomial.SumStep
public import SJSUFull.Analysis.PlanarBands
public import SJSUFull.Polynomial.EpochMatrices
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! The numerical premises of the planar million-year result can be stated
entirely in terms of finite integer records. The supplied block
summaries alone do not establish these premises. -/
public section
noncomputable section
namespace SJSUPacked
open SJSUAnalysis SJSUAnalysis.Orbital SJSUAnalysis.PlanarModel
open SJSUAnalysis.PlanarRecords PlanarSummary

@[expose] def reversePoint (z : PointI) : PointI :=
  fun i ↦ if i.1 = 0 then z i else -z i

theorem reverse_read (z : PointI) :
    readPoint (reversePoint z) 160 = flip (readPoint z 160) := by
  apply Prod.ext
  · rfl
  funext i a
  change ((-z (1,i,a) : ℤ):ℝ)/2^160 = -((z (1,i,a):ℝ)/2^160)
  rw [Int.cast_neg,neg_div]

/-- Row maxima are rounded outwards in the block file, with 48 bits for
the frame and 32 bits for the approximate inverse. -/
@[expose] def Covered (b p : ℕ → ℕ) (N : ℕ) : ℕ → List Row → Prop
  | k, [] => k = N
  | k, row::rest =>
    (∀ i, i < 10000 → b (k+i) ≤ (row.frame+1)*2^48 ∧ p (k+i+1) ≤ row.inverse) ∧
    Covered b p N (k+10000) rest

@[expose] def bNorm (b : ℕ → ℕ) (i : ℕ) := (b i:ℝ)/2^96
@[expose] def cNorm (p : ℕ → ℕ) (i : ℕ) := recordC (p i)

theorem monotoneC {a b : ℕ} (h : a ≤ b) : recordC a ≤ recordC b := by
  unfold recordC
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h) (by norm_num)) (by norm_num)

theorem Covered.covers {b p : ℕ → ℕ} {N k : ℕ} {rows : List Row} (h : Covered b p N k rows) :
    fmt.Covers (bNorm b) (cNorm p) N k rows := by
  induction rows generalizing k with
  | nil => exact h
  | cons r rs ih =>
    rw [Covered] at h
    rw [RecordFormat.Covers]
    refine ⟨?_,ih h.2⟩
    intro i hi
    have hh := h.1 i hi
    refine ⟨?_,monotoneC hh.2⟩
    have hb : (b (k+i):ℝ) ≤ ((r.frame:ℝ)+1)*2^48 := by exact_mod_cast hh.1
    change (b (k+i):ℝ)/2^96 ≤ recordB r.frame
    rw [recordB,show (2:ℝ)^96 = 2^48 * 2^48 by norm_num,← div_div]
    exact div_le_div_of_nonneg_right ((div_le_iff₀ (by norm_num)).mpr hb) (by norm_num)

/-- A family indexed by natural numbers. Only the closed vertex interval
and the half-open step interval occur in the tests. -/
structure Trace where
  vertex : ℕ → Corner
  step : ℕ → Data
  inverse : ℕ → MatrixI
  sample : ℕ → Fin 3 → Sample
  frameCap : ℕ → ℕ
  inverseCap : ℕ → ℕ

structure TraceTests (v : Trace) (rows : List Row) (s : Summary) (z : PointI) : Prop where
  start : (v.vertex 0).z = z
  bMax : ∀ i, i ≤ 4000000 → v.frameCap i ≤ 6*2^96
  pMax : ∀ i, i ≤ 4000000 → v.inverseCap i ≤ 11000000*2^32
  first : v.inverseCap 0 ≤ s.peakStart
  coverage : Covered v.frameCap v.inverseCap 4000000 0 rows
  inverses : ∀ i, i ≤ 4000000 → InverseRows (v.vertex i).F (v.inverse i)
    (v.frameCap i) (v.inverseCap i)
  elements : ∀ i, i ≤ 4000000 → ∀ k, Observed (readings k) (v.vertex i).z k (v.sample i k)
  intervals : ∀ i, i < 4000000 → EitherStep (v.step i) (v.vertex i) (v.vertex (i+1))

variable {v : Trace} {rows : List Row} {s : Summary} {z : PointI}

@[expose] def seen (v : Trace) (i : ℕ) := readCorner (v.vertex i)

theorem TraceTests.evidence (h : TraceTests v rows s z) :
    Evidence rows s (l^2) m (seen v 0).center (seen v) := by
  refine ⟨fun i ↦ path (v.step i),bNorm v.frameCap,cNorm v.inverseCap,?_⟩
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
    exact (monotoneC (h.pMax i hi)).trans (by norm_num [recordC])
  · exact monotoneC h.first
  · exact h.coverage.covers
  · intro i hi
    refine ⟨(v.inverseCap i:ℝ)/2^32,by positivity,?_,?_,(h.inverses i hi).rounded⟩
    · have hp : (v.inverseCap i:ℝ) ≤ 11000000*2^32 := by exact_mod_cast h.pMax i hi
      linarith
    rw [cNorm,recordC,mul_div_assoc]
  · exact fun i hi ↦ (h.intervals i hi).valid
  · exact fun i hi ↦ (h.intervals i hi).joins.joins _ _
  rw [sub_self,norm_zero]
  norm_num

theorem TraceTests.observe (h : TraceTests v rows s z) :
    VertexReadings (l^2) c readings 4000000 (seen v) :=
  Observed.readings fun i hi k ↦ ⟨v.sample i k,h.elements i hi k⟩

@[expose] def FullTest : Prop :=
  ∃ (u v : Trace), TraceTests u forwardRows forwardSummary Epoch.beginning.z ∧
    TraceTests v backwardRows backwardSummary (reversePoint Epoch.beginning.z)

theorem physicalMillion (h : FullTest) {x₀ : Phase} (hx : ‖x₀-center‖ ≤ 1/10^21) :
    Stable (l^2) c x₀ (-1000000) 1000000 bands := by
  obtain ⟨u,v,hp,hn⟩ := h
  have eq : (seen u 0).center = stored := by
    change readPoint (u.vertex 0).z 160 = _
    rw [hp.start,Epoch.initialState]
  have eq' : (seen v 0).center = flip stored := by
    change readPoint (v.vertex 0).z 160 = _
    rw [hn.start,reverse_read,Epoch.initialState]
  obtain ⟨j,B,C,hj⟩ := hp.evidence
  obtain ⟨j',B',C',hj'⟩ := hn.evidence
  have fp : Evidence forwardRows forwardSummary (l^2) m center (seen u) :=
    ⟨j,B,C,{ hj with initial := by rw [eq]; exact initial }⟩
  have fn : Evidence backwardRows backwardSummary (l^2) m (flip center) (seen v) :=
    ⟨j',B',C',{ hj' with initial := by rw [eq',flip_dist]; exact initial }⟩
  exact PlanarRecords.stability solar masses fp fn hp.observe hn.observe hx

end SJSUPacked
end
