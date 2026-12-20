/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Polynomial.Columns
public import SJSUFull.Polynomial.Endpoints
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! Initial and terminal phase spaces represented on the dyadic grid.
Each stored matrix is indexed first by output coordinate, then by input. -/
public section
noncomputable section
namespace SJSUPacked
open Set SJSUAnalysis

abbrev PointI := Idx → ℤ
abbrev MatrixI := Idx → PointI
structure Corner where
  z : PointI
  F : MatrixI

@[expose] def readPoint (z : PointI) (e : ℕ) : Phase :=
  (fun i a ↦ (z (0,i,a) : ℝ)/2^e,fun i a ↦ (z (1,i,a) : ℝ)/2^e)

theorem read_pick (z : PointI) (e : ℕ) (i : Idx) : pick (readPoint z e) i = (z i : ℝ)/2^e := by
  obtain ⟨b,i,a⟩ := i
  fin_cases b <;> rfl

@[expose] def byColumn (F : MatrixI) (j : Idx) : PointI := fun i ↦ F i j
@[expose] def readMap (F : MatrixI) (e : ℕ) :=
  columnsMap fun j ↦ readPoint (byColumn F j) e

@[expose] def readCorner (b : Corner) : Vertex Positions :=
  ⟨readPoint b.z 160,readMap b.F 96⟩

@[expose] def Meet (x : Track) (n b : ℕ) (u v : PointI) := ∀ i a,
  linked (x i a) n b (u (0,i,a)) (u (1,i,a)) (v (0,i,a)) (v (1,i,a)) = true

structure Connections (x : Track) (y : Table) (u v : Corner) : Prop where
  center : Meet x 74 165 u.z v.z
  frame : ∀ j, Meet (y j) 44 99 (byColumn u.F j) (byColumn v.F j)

variable {c : List ℤ} {n b : ℕ} {a d p q : ℤ}

theorem linked_terms (ok : linked c n b a d p q = true) :
    checked c n b = true ∧ c[0]?.getD 0 = a ∧ (derivative c)[0]?.getD 0 = d ∧
    matchesEnd c p = true ∧ matchesEnd (derivative c) q = true := by
  simp only [linked,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨hh,h0⟩,h1⟩,hp⟩,hq⟩ := ok
  refine ⟨hh,by rw [h0]; rfl,?_,hp,hq⟩
  match c with
  | [] => simp at h1
  | [_] => simp at h1
  | _::s::_ =>
    have eq : s = d := by simpa using h1
    simp [derivative,diffAux,eq]

namespace Meet
variable {x : Track} {u v : PointI}

theorem grid (h : Meet x n b u v) : OnGrid x n b :=
  fun i a ↦ (linked_terms (h i a)).1

theorem start (h : Meet x n b u v) (e : ℕ) : readPoint u e = arc x e 0 := by
  apply Prod.ext
  · funext i a
    change (u (0,i,a):ℝ)/2^e = actual (x i a) e 0
    rw [actual_zero,(linked_terms (h i a)).2.1]
  funext i a
  change (u (1,i,a):ℝ)/2^e = actual (derivative (x i a)) e 0
  rw [actual_zero,(linked_terms (h i a)).2.2.1]

theorem finish (h : Meet x n b u v) (e : ℕ) :
    ‖arc x e (1/4) - readPoint v e‖ ≤ 2/2^e := by
  rw [Prod.norm_def]
  apply max_le
  · apply config_bound (by positivity)
    intro i a
    change |actual (x i a) e (1/4) - (v (0,i,a):ℝ)/2^e| ≤ _
    exact read_end (linked_terms (h i a)).2.2.2.1 _
  apply config_bound (by positivity)
  intro i a
  change |actual (derivative (x i a)) e (1/4) - (v (1,i,a):ℝ)/2^e| ≤ _
  exact read_end (linked_terms (h i a)).2.2.2.2 _

end Meet

theorem Connections.joins {x : Track} {y : Table} {u v : Corner}
    (h : Connections x y u v) (κ : ℝ) (m : Fin 3 → ℝ) :
    Joins ((stepPath x y).jet κ m) (readCorner u) (readCorner v) (2*(1/2^160)) (24/2^96) := by
  refine ⟨h.center.start 160,?_,?_,?_,by norm_num⟩
  · change columnsMap _ = columnsMap _
    exact congrArg columnsMap (funext fun j ↦ (h.frame j).start 96)
  · exact (h.center.finish 160).trans (by norm_num)
  intro w
  change ‖combine (fun i ↦ arc (y i) 96 (1/4)) w -
    combine (fun j ↦ readPoint (byColumn v.F j) 96) w‖ ≤ _
  rw [combined_sub]
  exact (combined_bound (fun j ↦ (h.frame j).finish 96) w).trans_eq (by norm_num)

end SJSUPacked
end
