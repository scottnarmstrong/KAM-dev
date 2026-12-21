/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Replay.Checkpoints
public import SJSUFull.Replay.RowIndex

/-!
Logical reconstruction of the sequence obtained by restarting from saved
checkpoints. The two sides of each restart are kept distinct.
-/

public section
namespace SJSUReplay
open PlanarSummary

structure StepAt (a : Series) (rev : Bool) (i : Nat) : Prop where
  frame : (a.node i).b ≤ ((budget (limits rev).toArray i).frame+1)*2^48
  inverse : (a.node (i+1)).p ≤ (budget (limits rev).toArray i).inverse
  next : (a.node (i+1)).Good
  path : ∃ t : Vertex, interval (a.jet i) (a.node i) t = true ∧
    (if (i+1)%10000 = 0 then nearby t (a.node (i+1)) = true else t = a.node (i+1))

structure Restarted (a : Series) (rev : Bool) (n : Nat) : Prop where
  first : starts (a.node 0) (initial rev) (summary rev) = true
  steps : ∀ i, i < n → StepAt a rev i

namespace Method
variable {α : Type} (m : Method α)

/-- A sequence whose boundary values are always the prescribed checkpoints. -/
@[expose] def restarted (f : Nat → α) : Series where
  node i := (m.series (f (i/10000))).node (i%10000)
  jet i := (m.series (f (i/10000))).jet (i%10000)

variable {m} {x y : α} {k i n : Nat} {f : Nat → α} {rev : Bool}

theorem checkpoint_tests (h : m.block rev k x y = true) :
    m.Checked rev (10000*k) 10000 x ∧
    settle (budget (limits rev).toArray (10000*k+9999))
      ((m.series x).node 10000) (m.view y) = true := by
  let r := budget (limits rev).toArray (10000*k+9999)
  exact checked_part (done := fun t => settle r (m.view t) (m.view y)) h

theorem stepAt (h : m.block rev k (f k) (f (k+1)) = true) (hi : i < 10000) :
    StepAt (m.restarted f) rev (10000*k+i) := by
  let a := m.series (f k)
  have he : (m.restarted f).node (10000*k+i) = a.node i := by
    simp only [restarted,show (10000*k+i)/10000 = k by omega,
      show (10000*k+i)%10000 = i by omega,a]
  have hj : (m.restarted f).jet (10000*k+i) = a.jet i := by
    simp only [restarted,show (10000*k+i)/10000 = k by omega,
      show (10000*k+i)%10000 = i by omega,a]
  obtain ⟨check,last⟩ := checkpoint_tests h
  have hh : accept (budget (limits rev).toArray (10000*k+i))
      (a.node i) (a.jet i) (a.node (i+1)) = true :=
    check i hi
  simp only [accept,Bool.and_eq_true,decide_eq_true_eq] at hh
  by_cases fin : i = 9999
  · subst i
    have e : (m.restarted f).node (10000*k+9999+1) = m.view (f (k+1)) := by
      simp only [restarted,show (10000*k+9999+1)/10000 = k+1 by omega,
        show (10000*k+9999+1)%10000 = 0 by omega]
      rfl
    simp only [settle,Bool.and_eq_true,decide_eq_true_eq] at last
    constructor
    · rw [he]; exact hh.1.1.1
    · rw [e]; exact last.1.2
    · rw [e]; exact vertex_pass last.1.1
    simp only [he,hj,e,ite_eq_left (show (10000*k+9999+1)%10000 = 0 by omega)]
    exact ⟨_,hh.2,last.2⟩
  have e : (m.restarted f).node (10000*k+i+1) = a.node (i+1) := by
    simp only [restarted,show (10000*k+i+1)/10000 = k by omega,
      show (10000*k+i+1)%10000 = i+1 by omega,a]
  constructor
  · rw [he]; exact hh.1.1.1
  · rw [e]; exact hh.1.1.2
  · rw [e]; exact vertex_pass hh.1.2
  simp only [he,hj,e,ite_eq_right (show (10000*k+i+1)%10000 ≠ 0 by omega)]
  exact ⟨_,hh.2,rfl⟩

theorem of_blocks (hp : 0 < n)
    (h : ∀ k, k < n → m.block rev k (f k) (f (k+1)) = true) :
    Restarted (m.restarted f) rev (10000*n) := by
  constructor
  · have hh := h 0 hp
    simp only [block,part,Nat.mul_zero,Bool.and_eq_true] at hh
    exact hh.1
  intro i hi
  have hs := stepAt (i := i%10000)
    (h (i/10000) (by omega)) (by omega)
  rwa [Nat.div_add_mod] at hs

theorem of_all (hp : 0 < n) (h : m.blocksPass rev f n = true) :
    Restarted (m.restarted f) rev (10000*n) := by
  rw [blocksPass,List.all_eq_true] at h
  exact of_blocks hp fun k hk => h k (List.mem_range.mpr hk)

end Method
end SJSUReplay
