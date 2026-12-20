/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Polynomial.LocalProbe
public import SJSUFull.Polynomial.InverseProbe
public import SJSUFull.Analysis.Applications
public import SJSUFull.Analysis.Conversion
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! A planar validation theorem with integer-only local hypotheses.
Arbitrary generators may supply the witness lists. -/
public section
noncomputable section
namespace SJSUPacked
open SJSUAnalysis SJSUAnalysis.PlanarModel

@[expose] def solarI : ℤ := 57697771968001532410172269982053284731643835879416
@[expose] def massesI : Masses := Orbital.three
  1395421454359699355236462166807131316178308733
  417750932494184055510557333919189086653117777
  63812728183446124399693176727058357456362995

theorem mass_matches : mass massesI = m := by
  funext i
  fin_cases i <;> norm_num [m,mass,massesI,Orbital.three]

theorem solar_matches : |l^2 - (solarI : ℝ)/2^160| ≤ 1/2^160 := by
  rw [solarI,Int.cast_ofNat]
  exact gm_close

theorem mass_size : ∀ i, (massesI i).natAbs ≤ 2^160 := by
  intro i
  fin_cases i <;> decide +kernel

structure Data where
  x : Track
  y : Table
  p : Family

@[expose] def path (d : Data) := stepPath d.x d.y

structure StepTest (d : Data) (u v : Corner) : Prop where
  joins : Connections d.x d.y u v
  edges : EdgeProbes d.x solarI d.p
  trajectory : ∀ i a, centerProbe d.x d.p massesI i a = true
  transport : ∀ j i a, columnProbe (d.y j) d.p massesI i a = true

theorem StepTest.valid {d : Data} {u v : Corner} (h : StepTest d u v) :
    PathTests (l^2) m planarTolerance (family d.x d.p) (path d) := by
  have hh : Probes solarI massesI d.x d.y d.p :=
    ⟨h.joins.center.grid,fun i ↦ (h.joins.frame i).grid,h.edges,h.trajectory,h.transport⟩
  rw [← mass_matches]
  exact hh.path masses.gm solar_matches mass_size

@[expose] def AtVertex (v : Corner) := ∃ P, InverseRows v.F P (6*2^96) (11000000*2^32)

theorem AtVertex.valid {v : Corner} (hv : AtVertex v) :
    RoundedFrame (readCorner v) 6 11000000 (1/2^12) (18/2^60) := by
  obtain ⟨P,hP⟩ := hv
  have h := hP.rounded (u := v)
  norm_num at h
  norm_num
  exact h

variable {N : ℕ} {d : ℕ → Data} {v : ℕ → Corner}

structure ProofData (N : ℕ) (d : ℕ → Data) (v : ℕ → Corner) : Prop where
  vertices : ∀ i, i ≤ N → AtVertex (v i)
  intervals : ∀ i, i < N → StepTest (d i) (v i) (v (i+1))

theorem ProofData.pass (h : ProofData N d v) {z : Phase}
    (hi : ‖z-readPoint (v 0).z 160‖ ≤ 1/2^160) :
    Pass (l^2) m z N (fun i ↦ readCorner (v i)) (fun i ↦ path (d i))
      planarTolerance 11000000 (18/2^60) (24/2^96) (1/2^160) :=
  ⟨fun i hi ↦ (h.vertices i hi).valid,fun i hi ↦ ⟨_,(h.intervals i hi).valid⟩,
    fun i hi ↦ (h.intervals i hi).joins.joins _ _,hi⟩

/-- Two chains of integer data suffice for the smaller planar box.
The backward polynomials use positive local time after velocity reversal. -/
theorem million {d' : ℕ → Data} {v' : ℕ → Corner} {x₀ : Phase}
    (h : ProofData 4000000 d v) (h' : ProofData 4000000 d' v')
    (hi : readPoint (v 0).z 160 = stored) (hi' : readPoint (v' 0).z 160 = flip stored)
    (hx : ‖x₀-center‖ ≤ 1/10^22) :
    Enclosed (l^2) c x₀ 1000000 4000000 (fun i ↦ readCorner (v i))
      (fun i ↦ readCorner (v' i)) := by
  exact planarMillion masses
    (h.pass (by rw [hi]; exact initial))
    (h'.pass (by rw [hi',flip_dist]; exact initial)) hx

theorem quarterParams :
    Parameters 1 2 6 12000000 (2/10^32) (2/10^16) 1
      (2*(1/2^160)) (24/2^96) (12001/10^19) (1/10^22) (1/2^160) := by
  constructor
  · constructor <;> norm_num [delta, forcing, ell]
  · norm_num
  · norm_num

@[expose] def ends (u v : Corner) (i : ℕ) := if i = 0 then u else v

theorem quarterYear {x₀ : Phase} {u v : Corner} {q : Data}
    (h : StepTest q u v) (hu : AtVertex u) (hv : AtVertex v)
    (hi : readPoint u.z 160 = stored) (hx : ‖x₀-center‖ ≤ 1/10^22) :
    ForwardEnclosed (l^2) c x₀ (1/4) 1 (fun i ↦ readCorner (ends u v i)) := by
  have hh : ProofData 1 (fun _ ↦ q) (ends u v) := by
    constructor
    · intro i _
      unfold ends
      split <;> assumption
    intro i hi'
    rw [show i = 0 by omega]
    exact h
  rw [show (1:ℝ)/4 = years 1 by norm_num [years]]
  apply quarterParams.forward (by decide) masses planarAdmissible (planarRegime masses.gravity
    masses.exact) millionTest (by norm_num) (hh.pass ?_) hx
  change ‖center-readPoint u.z 160‖ ≤ _
  rw [hi]
  exact initial

end SJSUPacked
end
