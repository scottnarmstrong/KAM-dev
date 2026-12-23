/-
Copyright (c) 2026. All rights reserved.
-/
module
public import BookSingle

/-!
# Appending data to a checked trajectory

Each book is checked on its original bounds. One comparison per book
changes its bounds to the new envelope. No previously verified page
has to be copied into the appended record.
-/

@[expose] public section
namespace SS9.Log

theorem Band.Within.trans {p q r : Band} (h : p.Within q) (e : q.Within r) :
    p.Within r :=
  ⟨Nat.le_trans h.forward e.forward,Nat.le_trans h.inverse e.inverse,Nat.le_trans h.defect e.defect,
   fun i hi ↦ ⟨Nat.le_trans (e.squares i hi).1 (h.squares i hi).1,
    (h.squares i hi).2.1,Nat.le_trans (h.squares i hi).2.2 (e.squares i hi).2.2⟩,
   fun i hi ↦ ⟨Nat.le_trans (e.elements i hi).1 (h.elements i hi).1,
    (h.elements i hi).2.1,Nat.le_trans (h.elements i hi).2.2 (e.elements i hi).2.2⟩,
   fun i hi ↦ Nat.le_trans (h.tails i hi) (e.tails i hi)⟩

theorem Block.Ordered.widen {p q : Band} {r : Block} (h : r.Ordered p) (e : p.Within q) :
    r.Ordered q :=
  ⟨h.length,h.steps,h.halves,h.duration,h.limits.trans e⟩

inductive Ledger (p : Band) : Book → Nat → Nat → Nat → Nat → Nat → Nat → Prop
  | source {q s a i h b j k} (test : Checked q s a i h b j k)
      (envelope : q.inside p = true) : Ledger p s a i h b j k
  | join {l r a i h b j k c m n}
      (left : Ledger p l a i h b j k) (right : Ledger p r b j k c m n) :
      Ledger p (.join l r) a i h c m n

namespace Ledger
variable {p : Band} {s : Book} {a i h b j k : Nat} (w : Ledger p s a i h b j k)
include w

theorem counts : b = a + 3200*s.count ∧ j = i + s.sum Block.steps ∧ k = h + s.sum Block.halves := by
  induction w with
  | source test _ => exact test.counts
  | join _ _ l r =>
    simp only [Book.count,Book.sum]
    omega

theorem ordered {r : Block} (hr : s.contains r) : r.Ordered p := by
  induction w with
  | source test cap => exact (test.ordered hr).widen (Band.within cap)
  | join _ _ l r => exact Or.elim hr l r

theorem chain {P : Nat → Nat → Prop} (init : P a i)
    (next : ∀ r, s.contains r → r.Ordered p → P r.start r.offset → P r.stop (r.offset+r.steps)) :
    P b j := by
  induction w with
  | source test cap =>
    exact test.chain init fun r hr info ↦ next r hr (info.widen (Band.within cap))
  | join _ _ l r =>
    exact r (l init fun v hv ↦ next v (Or.inl hv)) fun v hv ↦ next v (Or.inr hv)

theorem locate (v : Nat) (lo : i ≤ v) (hi : v < j) :
    ∃ r, s.contains r ∧ r.offset ≤ v ∧ v < r.offset+r.steps := by
  let P := fun (_ n : Nat) ↦ v < n → ∃ r, s.contains r ∧ r.offset ≤ v ∧ v < r.offset+r.steps
  have init : P a i := fun lt ↦ (Nat.not_lt.mpr lo lt).elim
  refine w.chain init ?_ hi
  intro r hr _ prev ht
  rcases Nat.lt_or_ge v r.offset with earlier | current
  · exact prev earlier
  · exact ⟨r,hr,current,ht⟩

end Ledger

/-- B and C are integer bounds on a frame and its true inverse. -/
def Band.matrices (p : Band) (B C : Nat) : Bool :=
  decide (p.forward + 1 ≤ B*2^48) && decide (100000*p.inverse ≤ 99999*C*2^29) &&
  decide ((p.defect + 1)*200000 ≤ 2^48) && decide (C ≤ 2000000000)

/-- All distances in millionths of an AU, in the same order as the record. -/
structure Ranges where
  lower : Nat
  upper : Nat

def Ranges.lo (d : Ranges) (k : Nat) := digit word d.lower k
def Ranges.hi (d : Ranges) (k : Nat) := digit word d.upper k

def Ranges.valid (d : Ranges) (p : Band) (k : Nat) : Bool :=
  decide (0 < d.lo k) && decide (d.lo k < d.hi k) &&
  decide ((d.lo k*1000 + 1)^2 * 2^48 + 10^18 ≤ digit word p.sqLo k * 10^18) &&
  decide ((digit word p.sqHi k + 2)*10^18 ≤ (d.hi k*1000 - 1)^2 * 2^48)

def Ranges.check (d : Ranges) (p : Band) : Bool := every (d.valid p) 45

end SS9.Log
end
