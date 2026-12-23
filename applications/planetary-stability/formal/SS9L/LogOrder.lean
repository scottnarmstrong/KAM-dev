/-
Copyright (c) 2026. All rights reserved.
-/
module
public import Init

/-!
# Integer distance limits for the accepted intervals
-/
@[expose] public section
namespace SS9.Bands

def every (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | n+1 => f n && every f n

theorem every_at {f : Nat → Bool} {n : Nat} (h : every f n = true) (i : Nat)
    (hi : i < n) : f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    obtain ⟨last,rest⟩ := Bool.and_eq_true_iff.mp h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | lt
    · exact last
    · exact ih rest lt

-- Millionths of an AU. Entries 0 to 8 refer to heliocentric radii.
def low : Nat → Nat
  | 0 => 270000
  | 1 => 670000
  | 2 => 930000
  | 3 => 1240000
  | 4 => 4600000
  | 5 => 8000000
  | 6 => 17000000
  | 7 => 28000000
  | 8 => 27000000
  | 44 => 13000000
  | _ => 140000

def high : Nat → Nat
  | 0 => 510000
  | 1 => 780000
  | 2 => 1080000
  | 3 => 1800000
  | 4 => 5900000
  | 5 => 11000000
  | 6 => 22000000
  | 7 => 32000000
  | 8 => 52000000
  | _ => 86000000

end SS9.Bands
end
