/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Rational.RationalMatrix
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! Continuity tolerances between adjacent polynomial approximations. -/
public section
noncomputable section
namespace SJSURational
open SJSUAnalysis

variable {d : ℕ}

@[expose] def sample (x : Orbit d) (r : ℚ) : Point d :=
  fun i ↦ if i.1 = 0 then (x i.2.1 i.2.2).eval r else (speed x i.2.1 i.2.2).eval r

theorem read_sample (x : Orbit d) (r : ℚ) :
    readPoint (sample x r) = arc x r := by
  apply Prod.ext
  · funext i j
    exact (at_rat (x i j) r).symm
  funext i j
  exact (at_rat (speed x i j) r).symm

structure Meeting (x : Orbit d) (p q : Point d) (u : ℚ) : Prop where
  start : p = sample x 0
  stop : ∀ i, |sample x (1/4) i - q i| ≤ 2*u

theorem Meeting.initial {x : Orbit d} {p q : Point d} {u : ℚ} (h : Meeting x p q u) :
    readPoint p = arc x 0 := by
  rw [h.start,read_sample,Rat.cast_zero]

theorem Meeting.final {x : Orbit d} {p q : Point d} {u : ℚ} (h : Meeting x p q u)
    (hu : 0 ≤ u) : ‖arc x (1/4) - readPoint q‖ ≤ 2*(u:ℝ) := by
  have hp := (Rat.cast_nonneg (K := ℝ)).mpr hu
  rw [show (1/4:ℝ) = ((1/4:ℚ):ℝ) by norm_num,← read_sample]
  apply phase_bound (by positivity)
  intro i
  rw [pick_sub,read_pick,read_pick]
  simpa using (Rat.cast_le (K := ℝ)).mpr (h.stop i)

structure JoinCheck (b : Local d) (p q : Corner d) (u v : ℚ) : Prop where
  center : Meeting b.q p.z q.z u
  frame : ∀ i, Meeting (b.y i) (byColumn p.F i) (byColumn q.F i) v

@[expose] def frameUnit (d : ℕ) (v : ℚ) : ℝ := (6*d:ℝ)*(2*(v:ℝ))

theorem JoinCheck.sound {b : Local d} {p q : Corner d} {u v : ℚ}
    (h : JoinCheck b p q u v) (hu : 0 ≤ u) (hv : 0 ≤ v) (κ : ℝ) (m : Fin 3 → ℝ) :
    Joins ((stepPath b.q b.y).jet κ m) (readCorner p) (readCorner q)
      (2*(u:ℝ)) (frameUnit d v) := by
  refine ⟨h.center.initial,?_,h.center.final hu,?_,?_⟩
  · change columnsMap _ = columnsMap _
    exact congrArg columnsMap (funext fun j ↦ (h.frame j).initial)
  · intro w
    change ‖combine (fun i ↦ arc (b.y i) (1/4)) w -
      combine (fun j ↦ readPoint (byColumn q.F j)) w‖ ≤ _
    rw [combined_sub]
    exact combined_bound (fun j ↦ (h.frame j).final hv) w
  have hp := (Rat.cast_nonneg (K := ℝ)).mpr hv
  unfold frameUnit
  positivity

end SJSURational
end
