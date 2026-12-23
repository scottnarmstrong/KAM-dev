/-
Copyright (c) 2026. All rights reserved.
-/
module
public import SS9L.Unbased
public import SS9L.BulkProof
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Physical target of a complete pair of numerical paths

The only data at the handover are a common position and velocity
vector and the two frames recorded at year 150,000.
-/
@[expose] public section
noncomputable section
namespace SS9L
open SS9 SS9.Bands SS9.Edge
open SS9.Wide (Node)

variable {u v w a : Node} {s : ℕ → ℤ} {n m : ℕ}

def first (u : Node) : Node := {u with frame := Join.Later.first}
def before (s : ℕ → ℤ) (v : Node) : Node := {v with frame := Join.Later.last, state := s}
def after (s : ℕ → ℤ) (w : Node) : Node := {w with frame := Join.Later.later, state := s}

theorem pinned : Interface (first u) (before s v) (after s w) :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem through_year
    (left : Slice Bulk.test 0 19200000 n (first u) (before s v))
    {y : ℕ} (right : Slice Bulk.test 19200000 (128*y) m (after s w) a)
    (cap : y ≤ 1000000) (x₀ : State 3) (box : ‖x₀ - initial‖ ≤ 1/10^32) :
    Motion x₀ y := by
  have H := left.later right Bulk.correct pinned (by omega) x₀ box
  rwa [Nat.cast_mul,Nat.cast_ofNat,mul_div_cancel_left₀ _ (by norm_num : (128:ℝ) ≠ 0)] at H

theorem million
    (left : Slice Bulk.test 0 19200000 n (first u) (before s v))
    (right : Slice Bulk.test 19200000 128000000 m (after s w) a) :
    Motion initial 1000000 := by
  simpa only [Nat.cast_ofNat] using through_year left (y := 1000000) right
    (by decide) initial (by simp)

theorem integer_ranges : every (fun k ↦ decide (140000 ≤ low k ∧ high k ≤ 86000000 ∧
    (k < 9 → 270000 ≤ low k ∧ high k ≤ 52000000))) 45 = true := by decide +kernel

theorem bounds {q : Configuration 3} (h : InBands q) :
    (∀ i, 27/100 < len (q i) ∧ len (q i) < 52) ∧
    (∀ i j, i ≠ j → 14/100 < len (q i - q j) ∧ len (q i - q j) < 86) ∧
    13 < len (q 7 - q 8) := by
  have inside (k : ℕ) (hk : k < 45) : 14/100 ≤ lowerAU k ∧ upperAU k ≤ 86 ∧
      (k < 9 → 27/100 ≤ lowerAU k ∧ upperAU k ≤ 52) := by
    obtain ⟨l,r,c⟩ := of_decide_eq_true (every_at integer_ranges k hk)
    unfold lowerAU upperAU
    have H := (Nat.cast_le (α := ℝ)).mpr l
    have G := (Nat.cast_le (α := ℝ)).mpr r
    push_cast at H G
    refine ⟨by linarith only [H],by linarith only [G],?_⟩
    intro small
    have L := (Nat.cast_le (α := ℝ)).mpr (c small).1
    have R := (Nat.cast_le (α := ℝ)).mpr (c small).2
    push_cast at L R
    constructor <;> linarith only [L,R]
  refine ⟨?_,?_,?_⟩
  · intro i
    have p := (inside i.val (by omega)).2.2 i.isLt
    exact ⟨p.1.trans_lt (h.solar i).1,(h.solar i).2.trans_le p.2⟩
  · intro i j ne
    have p := inside _ (pair_index i j ne).2
    exact ⟨p.1.trans_lt (h.pair i j ne).1,(h.pair i j ne).2.trans_le p.2.1⟩
  · have H := (h.pair 7 8 (by decide)).1
    rw [neptune_pluto] at H
    norm_num [lowerAU,low] at H
    exact H

end SS9L
end
end
