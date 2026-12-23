/-
Copyright (c) 2026. All rights reserved.
-/
module
public import Init

/-!
# Integer block records

The raw file has four lines per block after the header. Each unsigned
word is a separate digit of a natural number, least significant first.
The two signed columns have the indicated biases. The step offset
is redundant and is verified against the preceding blocks.

This module uses no native evaluation. The data modules supply concrete
instances of the tests below, checked by kernel reduction.
-/

@[expose] public section
namespace SS9.Log

def word : Nat := 18446744073709551616
def smallWord : Nat := 1024
def nodeBias : Nat := 4503599627370496
def expBias : Nat := 500

def digit (q x : Nat) : Nat → Nat
  | 0 => x % q
  | i+1 => digit q (x/q) i

/-- Componentwise enclosure, with no additional high digits. -/
def between (q : Nat) : Nat → Nat → Nat → Nat → Nat → Bool
  | 0, l, u, a, b => l == 0 && u == 0 && a == 0 && b == 0
  | n+1, l, u, a, b =>
    decide (l%q ≤ a%q) && decide (a%q ≤ b%q) && decide (b%q ≤ u%q) &&
      between q n (l/q) (u/q) (a/q) (b/q)

structure Band where
  forward : Nat
  inverse : Nat
  defect : Nat
  sqLo : Nat
  sqHi : Nat
  nodeLo : Nat
  nodeHi : Nat
  tails : Nat

structure Block where
  offset : Nat
  start : Nat
  stop : Nat
  steps : Nat
  halves : Nat
  band : Band

def Band.inside (a p : Band) : Bool :=
  decide (a.forward ≤ p.forward) && decide (a.inverse ≤ p.inverse) &&
  decide (a.defect ≤ p.defect) &&
  between word 45 p.sqLo p.sqHi a.sqLo a.sqHi &&
  between word 27 p.nodeLo p.nodeHi a.nodeLo a.nodeHi &&
  between smallWord 31 0 p.tails 0 a.tails

/-- Check the counts in two units. A tick is 1/128 year and a half step is
1/256 year. The duration of one record is 25 Julian years. -/
def Block.accepts (r : Block) (p : Band) (tick index : Nat) : Bool :=
  (r.offset == index) && (r.start == tick) && (r.stop == tick + 3200) &&
  decide (0 < r.steps) && decide (r.halves ≤ r.steps) &&
  (2*r.steps == 6400 + r.halves) && r.band.inside p

def scan (p : Band) (last size split : Nat) :
    List Block → Nat → Nat → Nat → Bool
  | [], t, n, h => (t == last) && (n == size) && (h == split)
  | r :: rs, t, n, h => r.accepts p t n &&
    scan p last size split rs r.stop (n + r.steps) (h + r.halves)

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

/-- Pages bound the size of one kernel reduction. -/
inductive Book where
  | page : List Block → Book
  | join : Book → Book → Book

def Book.contains (r : Block) : Book → Prop
  | .page rs => r ∈ rs
  | .join a b => a.contains r ∨ b.contains r

/-- The six indices are the initial tick, step and half-step count,
followed by their final values. -/
inductive Checked (p : Band) : Book → Nat → Nat → Nat → Nat → Nat → Nat → Prop
  | page {rs a i h b j k} (test : scan p b j k rs a i h = true) :
      Checked p (.page rs) a i h b j k
  | join {l r a i h b j k c m n}
      (left : Checked p l a i h b j k) (right : Checked p r b j k c m n) :
      Checked p (.join l r) a i h c m n

end SS9.Log
end
