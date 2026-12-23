/-
Copyright (c) 2026. All rights reserved.
-/
module
public import YearClass
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Tolerances for annual radial observations

The numbers are squared distance differences in AU squared, and
their time derivatives per Julian year. The tolerance on each
observation is one part in ten thousand in these units.
-/
@[expose] public section
namespace SS9L.Census

structure Reading where
  z : Rat
  u : Rat

def slack : Rat := 1/10000

def Clear (p q : Reading) : Prop :=
  let A := -p.u + slack
  let B := q.u + slack
  let X := 3 * (p.z - slack) + max 0 (-p.u-slack) ^ 2
  let Y := 3 * (q.z - slack) + max 0 (q.u-slack) ^ 2
  A ≤ 0 ∨ B ≤ 0 ∨ 3*A*B < X*B + Y*A

instance (p q : Reading) : Decidable (Clear p q) := by
  unfold Clear
  infer_instance

def Allowed (p q : Reading) (n : ℕ) : Prop :=
  n = 0 ∧ ((p.z < -slack ∧ q.z < -slack) ∨ (slack < p.z ∧ slack < q.z ∧ Clear p q)) ∨
  n = 1 ∧ (p.z < -slack ∧ slack < q.z ∨ slack < p.z ∧ q.z < -slack) ∨
  n = 2 ∧ slack < p.z ∧ slack < q.z ∧ q.z + slack ≤ 1/1000 ∧ 3/20 ≤ q.u - slack

instance (p q : Reading) (n : ℕ) : Decidable (Allowed p q n) := by
  unfold Allowed
  infer_instance

noncomputable section
open Set Two

structure Matches (p : Reading) (x v : ℝ) : Prop where
  value : |x - p.z| ≤ (slack:ℝ)
  rate : |v - p.u| ≤ (slack:ℝ)

variable {p q : Reading} {x y u v : ℝ}

theorem Matches.positive (m : Matches p x u) (h : slack < p.z) : 0 < x := by
  have b : (slack:ℝ) < p.z := by exact_mod_cast h
  linarith only [b,(abs_le.mp m.value).1]

theorem Matches.negative (m : Matches p x u) (h : p.z < -slack) : x < 0 := by
  have b : (p.z:ℝ) < -(slack:ℝ) := by exact_mod_cast h
  linarith only [b,(abs_le.mp m.value).2]

theorem square_lower {a b : ℝ} (h : a ≤ b) : max 0 a ^ 2 ≤ b^2 := by
  cases le_total a 0 with
  | inl l => rw [max_eq_left l,zero_pow (by decide : 2 ≠ 0)]; exact sq_nonneg _
  | inr l => rw [max_eq_right l]; exact pow_le_pow_left₀ l h _

theorem Matches.clear (l : Matches p x u) (r : Matches q y v) (ok : Clear p q) :
    ∃ A B P Q : ℝ, -u ≤ A ∧ v ≤ B ∧ P ≤ 3*x+u^2 ∧ Q ≤ 3*y+v^2 ∧
      (A ≤ 0 ∨ B ≤ 0 ∨ 3*A*B < P*B + Q*A) := by
  let e : ℝ := slack
  refine ⟨-p.u + e, q.u + e, 3 * ((p.z:ℝ) - e) + max 0 (-(p.u:ℝ)-e)^2,
    3 * ((q.z:ℝ) - e) + max 0 ((q.u:ℝ)-e)^2,?_,?_,?_,?_,?_⟩
  · dsimp [e]; linarith only [(abs_le.mp l.rate).1]
  · dsimp [e]; linarith only [(abs_le.mp r.rate).2]
  · have H : -(p.u:ℝ)-e ≤ -u := by dsimp [e]; linarith only [(abs_le.mp l.rate).2]
    have K := square_lower H
    rw [neg_sq] at K
    exact add_le_add (by dsimp [e]; linarith only [(abs_le.mp l.value).1]) K
  · have H : (q.u:ℝ)-e ≤ v := by dsimp [e]; linarith only [(abs_le.mp r.rate).1]
    exact add_le_add (by dsimp [e]; linarith only [(abs_le.mp r.value).1]) (square_lower H)
  · unfold Clear at ok
    dsimp only [e]
    exact_mod_cast ok

variable {a b : ℝ} {f g h : ℝ → ℝ} {n : ℕ}

theorem resolve (c : Bend f g h a b) (u : Bend.Upper f h a b)
    (l : Matches p (f a) (g a)) (r : Matches q (f b) (g b)) (pass : Allowed p q n) :
    Count f g a b n := by
  rcases pass with ⟨rfl,⟨x,y⟩|⟨x,y,z⟩⟩|⟨rfl,z⟩|⟨rfl,x,y,p,q⟩
  · exact c.negative (l.negative x) (r.negative y)
  · obtain ⟨_,_,_,_,L,R,S,T,K⟩ := l.clear r z
    exact c.clear u (l.positive x) (r.positive y) L R S T K
  · apply c.opposite
    rcases z with ⟨x,y⟩|⟨x,y⟩
    · exact Or.inl ⟨l.negative x,r.positive y⟩
    · exact Or.inr ⟨l.positive x,r.negative y⟩
  · apply c.twin (l.positive x) (r.positive y)
    · have h := Rat.cast_le (K := ℝ) |>.mpr p
      push_cast at h
      linarith only [h,(abs_le.mp r.value).2]
    · have h := Rat.cast_le (K := ℝ) |>.mpr q
      push_cast at h
      linarith only [h,(abs_le.mp r.rate).1]

end
end SS9L.Census
end
