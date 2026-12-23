/-
Copyright (c) 2026. All rights reserved.
-/
module
public import SS9L.Reach
public import SS9L.SizeResult
import Mathlib.Tactic.NormNum

/-!
# One arithmetic hypothesis for each of the million Julian years

One function supplies the nodes at every anniversary. The year 150,000
has two representations with the same integer state. Their frames are
fixed to the verified change of basis. Each annual proof can use its own
polynomial coefficients, with its own number of accepted steps.
-/
@[expose] public section
noncomputable section
namespace SS9L.Annual
open SS9 SS9.Wide

structure Schedule where
  node : ℕ → Node
  center : ℕ → ℤ
  restart : Node

def Schedule.enter (a : Schedule) (y : ℕ) : Node :=
  if y = 0 then SS9L.first (a.node 0)
  else if y = 150000 then SS9L.after a.center a.restart
  else a.node y

def Schedule.exit (a : Schedule) (y : ℕ) : Node :=
  if y = 150000 then SS9L.before a.center (a.node y) else a.node y

def Schedule.passes (a : Schedule) (y n : ℕ) (s : ByteArray) : Prop :=
  accept Size.test (128*y) (128*(y+1)) n (a.enter y) (a.exit (y+1)) s = true

def Schedule.ready (a : Schedule) (y : ℕ) : Prop := ∃ n s, a.passes y n s

theorem Schedule.connects (a : Schedule) (y : ℕ) (hy : 0 < y) (reg : y ≠ 150000) :
    a.exit y = a.enter y := by
  simp only [Schedule.enter,Schedule.exit,ite_eq_right hy.ne',ite_eq_right reg]

theorem Schedule.part (a : Schedule) (i j : ℕ) (lt : i < j)
    (side : j ≤ 150000 ∨ 150000 ≤ i)
    (ok : ∀ y, i ≤ y → y < j → a.ready y) :
    ∃ n, Size.Part (128*i) (128*j) n (a.enter i) (a.exit j) := by
  induction j with
  | zero => omega
  | succ k ih =>
    obtain ⟨n,s,pass⟩ := ok k (by omega) (by omega)
    have h := Size.accepted pass
    by_cases single : i = k
    · exact ⟨n,by subst k; exact h⟩
    obtain ⟨m,left⟩ := ih (by omega) (by omega) (fun y l u ↦ ok y l (by omega))
    rw [a.connects k (by omega) (by omega)] at left
    exact ⟨m+n,left.join h⟩

theorem Schedule.covered (a : Schedule) (Y : ℕ) (pos : 0 < Y) (cap : Y ≤ 1000000)
    (ok : ∀ y < Y, a.ready y)
    (x : State 3) (box : ‖x - initial‖ ≤ 1/10^32) :
    Size.Detailed x Y := by
  by_cases early : Y ≤ 150000
  · obtain ⟨_,q⟩ := a.part 0 Y pos (.inl early) (fun y _ hy ↦ ok y hy)
    have H := q.early (by omega) x box
    simpa only [Nat.cast_mul,Nat.cast_ofNat,
      mul_div_cancel_left₀ _ (by norm_num : (128:ℝ) ≠ 0)] using H
  obtain ⟨_,f⟩ := a.part 0 150000 (by decide) (by omega) (fun y _ hy ↦ ok y (by omega))
  obtain ⟨_,g⟩ := a.part 150000 Y (by omega) (by omega) (fun y _ hy ↦ ok y hy)
  have H := f.later g ⟨rfl,rfl,rfl,rfl⟩ (by omega) x box
  simpa only [Nat.cast_mul,Nat.cast_ofNat,
    mul_div_cancel_left₀ _ (by norm_num : (128:ℝ) ≠ 0)] using H

theorem million (a : Schedule) (ok : ∀ y < 1000000, a.ready y)
    (x : State 3) (box : ‖x - initial‖ ≤ 1/10^32) :
    Size.Detailed x 1000000 := by
  simpa only [Nat.cast_ofNat] using a.covered 1000000 (by decide) (by decide) ok x box

theorem fallback (a : Schedule) (n m : ℕ → ℕ) (short full : ℕ → ByteArray)
    (ok : ∀ y < 1000000, a.passes y (n y) (short y) ∨ a.passes y (m y) (full y)) :
    Size.Detailed initial 1000000 := by
  apply million a _ initial (by simp)
  intro y hy
  rcases ok y hy with h | h
  · exact ⟨_,_,h⟩
  · exact ⟨_,_,h⟩

end SS9L.Annual
end
end
