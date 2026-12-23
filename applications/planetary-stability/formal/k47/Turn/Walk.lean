/-
Copyright (c) 2026. All rights reserved.
-/
module
public import Turn.Code
public import K47N.Connect
import Mathlib.Tactic.FinCases

/-!
# Joining the crossing data with the path checked by Lean
-/
@[expose] public section
namespace K47N.Turn
open K47 K47.Packed K47.Log

def Tally.get (k : Tally) (i : Fin 4) :=
  if i = 0 then k.stars else if i = 1 then k.b else if i = 2 then k.d else k.c

theorem Tally.get_plus (l r : Tally) (i : Fin 4) :
    (l.plus r).get i = l.get i + r.get i := by
  fin_cases i <;> rfl

theorem tally_get (v w : Node) (i : Fin 4) : (tally v w).get i = hit v w i.val := by
  fin_cases i <;> rfl

structure Marked (r : Tape) (n : ℕ) (k : Tally) : Prop where
  nodes : ∀ a ≤ n, ∀ i : Fin 4, safe (r.node a) i.val = true
  total : ∀ i : Fin 4, ∑ a ∈ Finset.range n, hit (r.node a) (r.node (a+1)) i.val = k.get i

def Walk (v w : Node) (n t : ℕ) (k : Tally) : Prop :=
  ∃ r : Tape, Section v w n t r ∧ Marked r n k

variable {u v w : Node} {p : Piece} {k l : Tally} {n m t d : ℕ}

theorem Walk.single (done : Passed p v w) (a : every (safe v) 4 = true)
    (b : every (safe w) 4 = true) : Walk v w 1 (ticks p) (tally v w) := by
  obtain ⟨r,h⟩ := (Path.single done).section_exists
  refine ⟨r,h,?_,?_⟩
  · intro j hj i
    rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl
    · rw [h.first]
      exact every_at a _ i.isLt
    · rw [h.last]
      exact every_at b _ i.isLt
  · intro i
    simp [h.first,h.last,tally_get]

theorem Walk.join (x : Walk u v n t k) (y : Walk v w m d l) :
    Walk u w (n+m) (t+d) (k.plus l) := by
  obtain ⟨r,hr,a⟩ := x
  obtain ⟨s,hs,b⟩ := y
  have left (i : ℕ) (hi : i ≤ n) : (append r s n t).node i = r.node i := by
    rcases hi.eq_or_lt with rfl|lt
    · simp [append,hs.first,hr.last]
    · simp [append,lt]
  have right (i : ℕ) : (append r s n t).node (n+i) = s.node i := by
    simp [append]
  refine ⟨_,hr.join hs,?_,?_⟩
  · intro j hj i
    by_cases small : j ≤ n
    · rw [left j small]
      exact a.nodes _ small _
    · have eq : (append r s n t).node j = s.node (j-n) := by
        simpa [Nat.add_sub_of_le (by omega : n ≤ j)] using right (j-n)
      rw [eq]
      exact b.nodes _ (by omega) _
  · intro i
    rw [Finset.sum_range_add,Tally.get_plus,← a.total i,← b.total i]
    apply congrArg₂ (· + ·)
    · apply Finset.sum_congr rfl
      intro j hj
      have := Finset.mem_range.mp hj
      rw [left j (by omega),left (j+1) (by omega)]
    · apply Finset.sum_congr rfl
      intro j _
      rw [right j,Nat.add_assoc,right (j+1)]

theorem Walk.good (x : Walk u w n t k) (ini : anchor u = true) :
    ∃ r : Tape, r.Good n t ∧ Marked r n k := by
  obtain ⟨r,h,mk⟩ := x
  refine ⟨r,⟨h.positive,h.start,h.stop,?_,?_,h.valid⟩,mk⟩
  · rw [h.first,← K47.Packed.First.epoch_point]
    funext j
    exact congrArg (fun z : ℤ ↦ (z:ℚ)/fine)
      (beq_iff_eq.mp (every_at ini _ (K47.Join.address j).isLt))
  · intro i hi
    exact beq_iff_eq.mpr (h.clock i hi)

variable {test : Evaluation} {i j a : ℕ} {s : ByteArray}

theorem read_sound (ok : NextCorrect test) {c : Read.Cursor}
    (left : Shared.frame v = true) (h : readCounts test w n t v c = some k) :
    Walk v w n t k := by
  induction n generalizing t v c k with
  | zero => simp [readCounts] at h
  | succ n ih =>
    rw [readCounts] at h
    obtain ⟨p,b,hp⟩ : ∃ p b, Read.piece c = (p,b) := ⟨_,_,rfl⟩
    obtain ⟨z,e,hz⟩ : ∃ z e, Read.node b = (z,e) := ⟨_,_,rfl⟩
    by_cases last : n = 0
    · subst n
      simp only [hp,hz,ite_true] at h
      split at h
      next cond =>
        simp only [Bool.and_eq_true,decide_eq_true_eq] at cond
        split at h
        next endCond =>
          simp only [Bool.and_eq_true,beq_iff_eq] at endCond
          simp only [Option.some.injEq] at h
          rw [← h,endCond.1.1]
          exact Walk.single (ok p v w left cond.1.2).1 cond.2 endCond.2
        next => cases h
      next => cases h
    · simp only [hp,hz,last,ite_false] at h
      split at h
      next cond =>
        simp only [Bool.and_eq_true,decide_eq_true_eq] at cond
        obtain ⟨⟨⟨_,dur⟩,step⟩,sv⟩ := cond
        obtain ⟨passed,right⟩ := ok p v z left step
        cases rest : readCounts test w n (t-ticks p) z e with
        | none => simp [rest] at h
        | some l =>
          simp only [rest,Option.map_some,Option.some.injEq] at h
          have more := ih right rest
          have safeZ : every (safe z) 4 = true := by
            obtain ⟨r,hr,mr⟩ := more
            have base (i : Fin 4) : safe z i.val = true := hr.first ▸ mr.nodes 0 (Nat.zero_le n) i
            simp only [every,Bool.and_eq_true]
            exact ⟨base 3,base 2,base 1,base 0,True.intro⟩
          have joined := (Walk.single passed sv safeZ).join more
          rwa [Nat.add_comm 1,Nat.add_sub_of_le dur,h] at joined
      next => cases h

structure Counted (test : Evaluation) (i j n : ℕ) (v w : Node) (k : Tally) : Prop where
  dates : i < j
  anchored : i = 0 → anchor v = true
  walk : NextCorrect test → Walk v w n (2*(j-i)) k

theorem accept_sound (h : acceptTurns test i j n v w k s = true) : Counted test i j n v w k := by
  simp only [acceptTurns,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨lt,atZero⟩,frame⟩,all⟩ := h
  refine ⟨lt,?_,fun ok ↦ read_sound ok frame all⟩
  intro e
  simpa [e] using atZero

theorem Counted.join (x : Counted test i j n u v k) (y : Counted test j a m v w l) :
    Counted test i a (n+m) u w (k.plus l) := by
  refine ⟨x.dates.trans y.dates,x.anchored,fun ok ↦ ?_⟩
  have all := (x.walk ok).join (y.walk ok)
  have := x.dates
  have := y.dates
  rwa [show 2*(j-i)+2*(a-j) = 2*(a-i) by omega] at all

theorem Link.counted (x : Link test i j n v w k) : Counted test i j n v w k := by
  induction x with
  | single h => exact accept_sound h
  | join _ _ ih jh => exact ih.join jh

end K47N.Turn
end
