/-
Copyright (c) 2026. All rights reserved.
-/
module
public import SS9L.PackedSound
public import SS9L.Step0
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Consecutive integer witnesses for the fixed 1969 initial value problem

The time stamps are counts of half ticks. One half tick is 1/256 Julian
year. The initial grid and the local clocks are checked explicitly.
-/
@[expose] public section
namespace SS9.Wide
open Coeff Bands Million

private theorem start_0 (j : Fin 2) (k : Fin 3) :
    First.left.point (j,0,k) = initialPoint (j,0,k) := by
  fin_cases j <;> fin_cases k <;>
    norm_num [Node.point,First.left,First.leftState,Join.address_apply,fine,
      initialPoint,qGrid,vGrid]

private theorem start_1 (j : Fin 2) (k : Fin 3) :
    First.left.point (j,1,k) = initialPoint (j,1,k) := by
  fin_cases j <;> fin_cases k <;>
    norm_num [Node.point,First.left,First.leftState,Join.address_apply,fine,
      initialPoint,qGrid,vGrid]

private theorem start_2 (j : Fin 2) (k : Fin 3) :
    First.left.point (j,2,k) = initialPoint (j,2,k) := by
  fin_cases j <;> fin_cases k <;>
    norm_num [Node.point,First.left,First.leftState,Join.address_apply,fine,
      initialPoint,qGrid,vGrid]

private theorem start_3 (j : Fin 2) (k : Fin 3) :
    First.left.point (j,3,k) = initialPoint (j,3,k) := by
  fin_cases j <;> fin_cases k <;>
    norm_num [Node.point,First.left,First.leftState,Join.address_apply,fine,
      initialPoint,qGrid,vGrid]

private theorem start_4 (j : Fin 2) (k : Fin 3) :
    First.left.point (j,4,k) = initialPoint (j,4,k) := by
  fin_cases j <;> fin_cases k <;>
    norm_num [Node.point,First.left,First.leftState,Join.address_apply,fine,
      initialPoint,qGrid,vGrid]

private theorem start_5 (j : Fin 2) (k : Fin 3) :
    First.left.point (j,5,k) = initialPoint (j,5,k) := by
  fin_cases j <;> fin_cases k <;>
    norm_num [Node.point,First.left,First.leftState,Join.address_apply,fine,
      initialPoint,qGrid,vGrid]

private theorem start_6 (j : Fin 2) (k : Fin 3) :
    First.left.point (j,6,k) = initialPoint (j,6,k) := by
  fin_cases j <;> fin_cases k <;>
    norm_num [Node.point,First.left,First.leftState,Join.address_apply,fine,
      initialPoint,qGrid,vGrid]

private theorem start_7 (j : Fin 2) (k : Fin 3) :
    First.left.point (j,7,k) = initialPoint (j,7,k) := by
  fin_cases j <;> fin_cases k <;>
    norm_num [Node.point,First.left,First.leftState,Join.address_apply,fine,
      initialPoint,qGrid,vGrid]

private theorem start_8 (j : Fin 2) (k : Fin 3) :
    First.left.point (j,8,k) = initialPoint (j,8,k) := by
  fin_cases j <;> fin_cases k <;>
    norm_num [Node.point,First.left,First.leftState,Join.address_apply,fine,
      initialPoint,qGrid,vGrid]

theorem First.epoch_point : First.left.point = initialPoint := by
  funext i
  obtain ⟨j,a,k⟩ := i
  fin_cases a
  · exact start_0 j k
  · exact start_1 j k
  · exact start_2 j k
  · exact start_3 j k
  · exact start_4 j k
  · exact start_5 j k
  · exact start_6 j k
  · exact start_7 j k
  · exact start_8 j k

structure Tape where
  node : ℕ → Node
  piece : ℕ → Piece
  stamp : ℕ → ℕ
  annual : ℕ → ℕ

namespace Tape
variable (r : Tape)

def clock (i : ℕ) :=
  r.stamp (i+1) == r.stamp i + (if (r.piece i).half then 1 else 2)

def verify (n t : ℕ) : Bool :=
  decide (0 < n) && r.stamp 0 == 0 && r.stamp n == t &&
  every (fun k ↦ decide ((r.node 0).state k = First.left.state k)) 54 &&
  every (fun i ↦ r.clock i && (r.piece i).accept (r.node i) (r.node (i+1))) n

noncomputable section

def trace : Trace :=
  ⟨fun i ↦ (r.stamp i:ℚ)/8,fun i ↦ (r.node i).corner,fun i ↦ (r.piece i).segment⟩

structure Good (r : Tape) (n t : ℕ) : Prop where
  positive : 0 < n
  first : r.stamp 0 = 0
  stop : r.stamp n = t
  initial : (r.node 0).point = initialPoint
  dates : ∀ i < n, r.clock i = true
  steps : ∀ i < n, Passed (r.piece i) (r.node i) (r.node (i+1))

variable {r} {n t : ℕ}

theorem verified (h : r.verify n t = true) : r.Good n t := by
  simp only [verify,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨pos,ini⟩,stop⟩,start⟩,steps⟩ := h
  refine ⟨pos,ini,stop,?_,fun i hi ↦ ((Bool.and_eq_true _ _).mp (every_at steps i hi)).1,
    fun i hi ↦ Passed.of_accept ((Bool.and_eq_true _ _).mp (every_at steps i hi)).2⟩
  rw [← First.epoch_point]
  funext i
  exact congrArg (fun z : ℤ ↦ (z:ℚ)/fine)
    (of_decide_eq_true (every_at start _ (Join.address i).isLt))

namespace Good
variable (h : r.Good n t)
include h

theorem width {i : ℕ} (hi : i < n) :
    r.trace.time (i+1) - r.trace.time i = (r.piece i).width := by
  have E := h.dates i hi
  rw [clock,beq_iff_eq] at E
  change (r.stamp (i+1):ℚ)/8 - (r.stamp i:ℚ)/8 = _
  rw [E,Piece.width,Piece.inv]
  split <;> push_cast <;> ring

theorem start : r.trace.time 0 = 0 := by simp [trace,h.first]

theorem trace_test : r.trace.Test directLimits n ((t:ℚ)/256) := by
  refine ⟨h.positive,h.start,?_,h.initial,?_,?_⟩
  · change (r.stamp n:ℚ)/8 = _
    rw [h.stop]
    ring
  · rintro (_|i) hi
    · exact (h.steps 0 h.positive).left_ok
    · exact (h.steps i hi).right_ok
  · intro i hi
    rw [h.width hi]
    exact (h.steps i hi).arc

end Good
end
end Tape
end SS9.Wide
end
