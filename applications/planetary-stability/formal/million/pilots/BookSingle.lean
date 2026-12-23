/-
Copyright (c) 2026. All rights reserved.
-/
module
public import BookIndex

/-!
# Meaning of the integer block checks

Coordinates in this file are integer fields of the record. In particular
the time and the number of accepted steps have different units.
-/

@[expose] public section
namespace SS9.Log

theorem between_digit {q n l u a b : Nat} (h : between q n l u a b = true)
    (j : Nat) (hj : j < n) :
    digit q l j ≤ digit q a j ∧ digit q a j ≤ digit q b j ∧ digit q b j ≤ digit q u j := by
  induction n generalizing l u a b j with
  | zero => omega
  | succ n ih =>
    simp only [between, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨lo, ord⟩, hi⟩, next⟩ := h
    cases j with
    | zero => exact ⟨lo,ord,hi⟩
    | succ k => exact ih next k (Nat.lt_of_succ_lt_succ hj)

/-- Every digit of each distance and orbital interval lies between the
corresponding endpoints of the enclosing row. -/
structure Band.Within (a p : Band) : Prop where
  forward : a.forward ≤ p.forward
  inverse : a.inverse ≤ p.inverse
  defect : a.defect ≤ p.defect
  squares : ∀ i < 45, digit word p.sqLo i ≤ digit word a.sqLo i ∧
    digit word a.sqLo i ≤ digit word a.sqHi i ∧ digit word a.sqHi i ≤ digit word p.sqHi i
  elements : ∀ i < 27, digit word p.nodeLo i ≤ digit word a.nodeLo i ∧
    digit word a.nodeLo i ≤ digit word a.nodeHi i ∧ digit word a.nodeHi i ≤ digit word p.nodeHi i
  tails : ∀ i < 31, digit smallWord a.tails i ≤ digit smallWord p.tails i

theorem Band.within {a p : Band} (h : a.inside p = true) : a.Within p := by
  simp only [Band.inside, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨b,c⟩,e⟩,sq⟩,nodes⟩,tails⟩ := h
  exact ⟨b,c,e,between_digit sq,between_digit nodes,fun i hi ↦ (between_digit tails i hi).2.2⟩

structure Block.Ordered (r : Block) (p : Band) : Prop where
  length : r.stop = r.start + 3200
  steps : 0 < r.steps
  halves : r.halves ≤ r.steps
  duration : 2*r.steps = 6400 + r.halves
  limits : r.band.Within p

theorem Block.ordered {r : Block} {p : Band} {a i : Nat} (h : r.accepts p a i = true) :
    r.start = a ∧ r.offset = i ∧ r.Ordered p := by
  simp only [Block.accepts, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨off,t⟩,len⟩,pos⟩,half⟩,dur⟩,bd⟩ := h
  exact ⟨t,off,by rw [← t] at len; exact ⟨len,pos,half,dur,Band.within bd⟩⟩

def Book.count : Book → Nat
  | .page rs => rs.length
  | .join l r => l.count + r.count

def Book.sum (f : Block → Nat) : Book → Nat
  | .page rs => (rs.map f).sum
  | .join l r => l.sum f + r.sum f

variable {p : Band} {a i h b j k : Nat} {s : Book}

private theorem page_counts {rs : List Block} (w : scan p b j k rs a i h = true) :
    b = a + 3200 * rs.length ∧ j = i + (rs.map Block.steps).sum ∧
    k = h + (rs.map Block.halves).sum := by
  induction rs generalizing a i h with
  | nil =>
    simp only [scan, Bool.and_eq_true, beq_iff_eq] at w
    simp only [List.length_nil, List.map_nil, List.sum_nil, Nat.mul_zero, Nat.add_zero]
    exact ⟨w.1.1.symm,w.1.2.symm,w.2.symm⟩
  | cons r rs ih =>
    obtain ⟨test,tail⟩ := Bool.and_eq_true_iff.mp w
    obtain ⟨start,_,info⟩ := Block.ordered test
    obtain ⟨t,n,q⟩ := ih tail
    have := info.length
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    omega

theorem Checked.counts (w : Checked p s a i h b j k) :
    b = a + 3200 * s.count ∧ j = i + s.sum Block.steps ∧ k = h + s.sum Block.halves := by
  induction w with
  | page test => exact page_counts test
  | join _ _ l r =>
    simp only [Book.count,Book.sum]
    omega

private theorem page_ordered {rs : List Block} (w : scan p b j k rs a i h = true)
    {r : Block} (hr : r ∈ rs) : r.Ordered p := by
  induction rs generalizing a i h with
  | nil => cases hr
  | cons x xs ih =>
    obtain ⟨test,tail⟩ := Bool.and_eq_true_iff.mp w
    rcases List.mem_cons.mp hr with rfl | rest
    · exact (Block.ordered test).2.2
    · exact ih tail rest

theorem Checked.ordered (w : Checked p s a i h b j k) {r : Block}
    (hr : s.contains r) : r.Ordered p := by
  induction w with
  | page test => exact page_ordered test hr
  | join _ _ l r => exact Or.elim hr l r

private theorem page_chain {P : Nat → Nat → Prop} {rs : List Block}
    (w : scan p b j k rs a i h = true) (init : P a i)
    (next : ∀ r ∈ rs, r.Ordered p → P r.start r.offset → P r.stop (r.offset+r.steps)) :
    P b j := by
  induction rs generalizing a i h with
  | nil =>
    simp only [scan,Bool.and_eq_true,beq_iff_eq] at w
    rw [← w.1.1,← w.1.2]
    exact init
  | cons x xs ih =>
    obtain ⟨test,tail⟩ := Bool.and_eq_true_iff.mp w
    obtain ⟨rfl,rfl,good⟩ := Block.ordered test
    exact ih tail (next x List.mem_cons_self good init)
      (fun r hr ↦ next r (List.mem_cons_of_mem _ hr))

theorem Checked.chain (w : Checked p s a i h b j k) {P : Nat → Nat → Prop}
    (init : P a i)
    (next : ∀ r, s.contains r → r.Ordered p → P r.start r.offset → P r.stop (r.offset+r.steps)) :
    P b j := by
  induction w with
  | page test => exact page_chain test init next
  | join _ _ l r =>
    exact r (l init fun x hx ↦ next x (Or.inl hx)) fun x hx ↦ next x (Or.inr hx)

theorem Checked.locate (w : Checked p s a i h b j k) (v : Nat) (lo : i ≤ v) (hi : v < j) :
    ∃ r, s.contains r ∧ r.offset ≤ v ∧ v < r.offset+r.steps := by
  let P := fun (_ n : Nat) ↦ v < n → ∃ r, s.contains r ∧ r.offset ≤ v ∧ v < r.offset+r.steps
  have init : P a i := fun hlt ↦ (Nat.not_lt.mpr lo hlt).elim
  refine w.chain init ?_ hi
  intro r hr _ prev ht
  rcases Nat.lt_or_ge v r.offset with lt | ge
  · exact prev lt
  · exact ⟨r, hr, ge, ht⟩

end SS9.Log
end
