/-
Copyright (c) 2026. All rights reserved.
-/
module
public import SS9Wide.ColumnRate
public import SS9Wide.SumEntry
public import SS9Wide.Family
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A uniform physical box 30,000 times wider than the original

The four bounds concern the two stored images of the physical input.
They are an alternative sufficient condition for arbitrary data.
-/
@[expose] public section
noncomputable section
namespace SS9Wide.Full
open SS9 SS9.Data SS9.Million Set SS9L SS9L.Size

def first : ℝ → ℝ := affine (525/10^23) (204/10^31)
def last : Barrier := ⟨104/10^21,6/10^21,344/10^10,330000000000⟩
def earlySum : ℝ := 152/10^22
def lateSum : ℝ := 14/10^19
def radius : ℝ := 3/10^28

theorem first_ok : SumRate first earlyTime earlySum := by
  have limits (t : ℝ) (ht : t ∈ Icc 0 earlyTime) : first t ∈ Icc 0 (535/10^23) := by
    unfold first affine
    unfold earlyTime at ht
    constructor <;> linarith only [ht.1,ht.2]
  constructor
  · intro t ht
    have cap := limits t ht
    exact ⟨cap.1,cap.2.trans (by norm_num [ceiling])⟩
  · intro t h ht fin step
    have hn := (by norm_num : (0:ℝ) ≤ 1/8).trans step.1
    have cap := limits t ⟨ht,(le_add_of_nonneg_right hn).trans fin⟩
    have ab : 54 * (first t - first 0) + earlySum ≤ 206/10^22 := by
      have base : first 0 = 525/10^23 := by norm_num [first,affine]
      unfold earlySum
      linarith only [base,cap.2]
    have cost : sumCost (535/10^23) (206/10^22) ≤ 204/10^31 := by
      norm_num [sumCost,charge,columnError,tightReach,Budget.resize,budget,Budget.joinError,
        stateUnit,matrixUnit]
    exact (mul_le_mul_of_nonneg_left ((sumCost_mono cap.1 cap.2 ab).trans cost) hn).trans
      (le_of_eq (by unfold first affine; ring))

theorem last_ok : SumRate last.radius lateTime lateSum := by
  apply SumRate.reciprocal
  · constructor <;> norm_num [last,Barrier.radius,lateTime,ceiling]
  · intro r hr
    norm_num [last,lateSum,sumCost,charge,columnError,tightReach,Budget.resize,budget,
      Budget.joinError,stateUnit,matrixUnit]
    linarith only [hr.1,sq_nonneg r,sq_nonneg (r - 21/10^20)]

structure Fits (a b c d : ℝ) : Prop where
  start : entry a ≤ first 0
  next : handoff a b (first earlyTime - first 0) ≤ last.radius 0
  sumStart : entrySum a c ≤ earlySum
  sumNext : handoffSum a d (first earlyTime - first 0) ≤ lateSum

theorem fits :
    Fits (17490471*radius) (171654111*radius) (50362116*radius) (3234585955*radius) := by
  constructor <;> norm_num [radius,entry,handoff,entrySum,handoffSum,stateUnit,first,affine,
    last,Barrier.radius,earlySum,lateSum,earlyTime]

variable {m n : ℕ} {u v w z : SS9.Wide.Node} {a b c d : ℝ} {x₀ : State 3}

theorem flexible (cost : Fits a b c d) (win : Windows x₀ a b c d) :
    Ready first last.radius x₀ := by
  intro u v w z r s M N t j l k start date att endtime
  have inv := (l.leg.checked.bounded (Nat.zero_le _)).backward
  refine ⟨(opening att win.toWindow start inv).trans cost.start,
    first_ok.sweep l date.le ((opening_sum att win start inv).trans cost.sumStart),?_⟩
  intro y inc
  have back (w : State 3) : ‖(k.mesh.node 0).frame.symm w‖ ≤ 2000000000 * ‖w‖ :=
    ((k.leg.checked.bounded (Nat.zero_le _)).backward _).trans
      (mul_le_mul_of_nonneg_right (by norm_num [budget]) (norm_nonneg _))
  have entry := crossing att win.toWindow start inv back inc
  have amount := crossing_sum att win start inv back inc
  exact ⟨entry.trans cost.next,last_ok.sweep k endtime.le (amount.trans cost.sumNext)⟩

theorem ready (box : ‖x₀ - initial‖ ≤ 3/10^28) : Ready first last.radius x₀ :=
  flexible fits (uniform_windows box)

variable (h : Part 0 19200000 n u v) (g : Part 19200000 128000000 m w z)
    (matchFrames : Interface u v w)
include h g matchFrames

theorem nearby (x₀ : State 3) (box : ‖x₀ - initial‖ ≤ 3/10^28) :
    Detailed x₀ 1000000 :=
  Ready.million (ready box) h g matchFrames

theorem family (x₀ : State 3) (box : ‖x₀ - initial‖ ≤ 3/10^28) :
    ∃ x : ℝ → State 3, x 0 = x₀ ∧ Follows acceleration x 0 1000000 ∧
      (∀ y, y 0 = x₀ → Follows acceleration y 0 1000000 → EqOn x y (Icc 0 1000000)) ∧
      ∀ s τ, Allowed s τ 1000000 → Detailed (dilate s (x τ)) 1000000 := by
  obtain ⟨x,hx,r⟩ := Ready.orbit (ready box) h g matchFrames
  exact ⟨x,hx,r.ode,fun _ hy dy ↦ unique_separated r.ode dy (hy.trans hx.symm) r.sep,
    fun _ _ ht ↦ r.similar ht⟩

end SS9Wide.Full
end
end
