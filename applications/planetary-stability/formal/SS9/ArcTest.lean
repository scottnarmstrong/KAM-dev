/-
Copyright (c) 2026. All rights reserved.
-/
module
public import SS9.Variation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Endpoint identities and the deduction of all continuous tests on a closed arc. -/
@[expose] public section
noncomputable section
namespace SS9.Coeff
open Set Polynomial

/-- At the left endpoint the derivative may differ from the stored velocity. -/
structure JoinTest (x : Orbit 3) (h ε : ℚ) (u v : Point 3) : Prop where
  position : ∀ i a, (x i a).eval 0 = u (0,i,a)
  velocity : ∀ i a, |u (1,i,a) - (speed x i a).eval 0| ≤ ε
  final_position : ∀ i a, (x i a).eval h = v (0,i,a)
  final_velocity : ∀ i a, (speed x i a).eval h = v (1,i,a)

variable {h ε m : ℚ} {u v : Point 3} {x : Orbit 3}
namespace JoinTest
variable (c : JoinTest x h ε u v)
include c

theorem initial : read x 0 = (readPoint u).1 := by
  funext i a
  change value 0 (x i a) = (u (0,i,a):ℝ)
  rw [← c.position]
  simpa only [Rat.cast_zero] using at_rat (x i a) 0

theorem error (he : 0 ≤ ε) : ‖(readPoint u).2 - read (speed x) 0‖ ≤ (ε:ℝ) := by
  apply config_bound (by exact_mod_cast he)
  intro i a
  change |(u (1,i,a):ℝ)-value 0 (speed x i a)| ≤ _
  rw [show value 0 (speed x i a) = ((speed x i a).eval 0:ℚ) by
    simpa only [Rat.cast_zero] using at_rat (speed x i a) 0]
  simpa only [Rat.cast_abs,Rat.cast_sub] using (Rat.cast_le (K := ℝ)).mpr (c.velocity i a)

theorem final : arc x h = readPoint v := by
  apply Prod.ext
  · funext i a
    change value h (x i a) = (v (0,i,a):ℝ)
    rw [at_rat,c.final_position]
  · funext i a
    change value h (speed x i a) = (v (1,i,a):ℝ)
    rw [at_rat,c.final_velocity]
end JoinTest

structure ArcTest (s : Segment) (h m : ℚ) (c : Ratios) (l : Limits)
    (a b : Corner 3) : Prop where
  width : 1/8 ≤ h ∧ h ≤ 1/4
  field : ResidualTest s h m c l
  state : JoinTest s.q h (8/2^160) a.z b.z
  basis : ∀ j, JoinTest (s.y j) h (8/2^96) (byColumn a.F j) (byColumn b.F j)

variable {s : Segment} {c : Ratios} {l : Limits} {a b : Corner 3} {p : Budget}
namespace ArcTest
variable (r : ArcTest s h m c l a b)
include r

theorem basis_start (w : State 3) :
    ((stepPath s.q s.y).basis 0 w).1 = (readMap a.F w).1 := by
  change (combine (fun i ↦ arc (s.y i) 0) w).1 =
    (combine (fun i ↦ readPoint (byColumn a.F i)) w).1
  rw [combine_fst, combine_fst]
  congr 1
  funext i
  exact (r.basis i).initial

theorem basis_error (w : State 3) :
    ‖(readMap a.F w).2 - ((stepPath s.q s.y).basis 0 w).2‖ ≤
      8 * 54 * matrixUnit * ‖w‖ := by
  change ‖(combine (fun i ↦ readPoint (byColumn a.F i)) w).2 -
    (combine (fun i ↦ arc (s.y i) 0) w).2‖ ≤ _
  rw [combine_snd,combine_snd,combined_sub]
  have z := combined_bound (fun i ↦ (r.basis i).error (by norm_num)) w
  refine z.trans (le_of_eq ?_)
  norm_num [matrixUnit]

theorem basis_end (w : State 3) :
    (stepPath s.q s.y).basis h w = readMap b.F w := by
  change combine (fun i ↦ arc (s.y i) h) w = combine (fun i ↦ readPoint (byColumn b.F i)) w
  congr 1
  funext i
  exact (r.basis i).final

theorem checked (left : FrameTest a l.B l.inv) (right : FrameTest b l.B l.inv)
    (hp : p.Admissible) (valid : l.Valid p) (hm : 0 < m) (mass : MassBound (ratios c)) :
    (stepPath s.q s.y).Checked (newton m (ratios c)) (newtonJac m (ratios c))
      left.vertex right.vertex p h := by
  refine ⟨?_,left.bounded hp valid.forward valid.backward,
    right.bounded hp valid.forward valid.backward,
    fun t _ ↦ (arc_deriv s.q t).hasDerivWithinAt,?_,
    fun t _ w ↦ (step_deriv s.q s.y t w).hasDerivWithinAt,
    fun _ ht ↦ r.field.nominal_error ht hm mass valid,
    fun _ ht w ↦ r.field.variation_bound hm mass valid ht w,
    r.state.initial,?_,r.basis_start,r.basis_error,r.state.final,r.basis_end⟩
  · exact ⟨by simpa using (Rat.cast_le (K := ℝ)).mpr r.width.1,
      by simpa using (Rat.cast_le (K := ℝ)).mpr r.width.2⟩
  · exact fun t _ ↦ (read_deriv (second s.q) t).continuousAt.continuousWithinAt
  · exact (r.state.error (by norm_num)).trans (le_of_eq (by norm_num [stateUnit]))

end ArcTest
end SS9.Coeff
end
end
