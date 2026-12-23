/-
Copyright (c) 2026. All rights reserved.
-/
module
public import K47N.Path
public import K47.PackedTape

/-!
# Connecting independently checked numerical paths

The appended tape uses the first path up to the join, then the second
path with a shifted clock. State, frame and inverse proposal agree at the
join because the two path proofs share the same node.
-/
@[expose] public section
namespace K47N
open K47 K47.Log K47.Packed

structure Section (v w : Node) (n t : ℕ) (r : Tape) : Prop where
  positive : 0 < n
  first : r.node 0 = v
  last : r.node n = w
  start : r.stamp 0 = 0
  stop : r.stamp n = t
  clock : ∀ i < n, r.stamp (i+1) = r.stamp i + ticks (r.piece i)
  valid : ∀ i < n, Passed (r.piece i) (r.node i) (r.node (i+1))

variable {u v w : Node} {r a b : Tape} {n m t d : ℕ}

def append (a b : Tape) (n t : ℕ) : Tape where
  node i := if i < n then a.node i else b.node (i-n)
  piece i := if i < n then a.piece i else b.piece (i-n)
  stamp i := if i < n then a.stamp i else t+b.stamp (i-n)
  annual _ := 0

theorem Section.join (l : Section u v n t a) (h : Section v w m d b) :
    Section u w (n+m) (t+d) (append a b n t) := by
  have pos := l.positive
  have corner (i : ℕ) (hi : i ≤ n) :
      (append a b n t).node i = a.node i ∧ (append a b n t).stamp i = a.stamp i := by
    rcases hi.eq_or_lt with rfl|lt
    · simp [append,h.first,l.last,h.start,l.stop]
    · simp [append,lt]
  refine ⟨by omega,(corner 0 (by omega)).1.trans l.first,?_,
    (corner 0 (by omega)).2.trans l.start,?_,?_,?_⟩
  · simp [append,h.last]
  · simp [append,h.stop]
  · intro i hi
    by_cases small : i < n
    · rw [(corner _ small).2,(corner _ small.le).2]
      simpa only [append,ite_eq_left small] using l.clock i small
    · have h' := h.clock (i-n) (by omega)
      simp only [append,ite_eq_right small,ite_eq_right (by omega : ¬ i+1 < n),
        show i+1-n = (i-n)+1 by omega,h',Nat.add_assoc]
  · intro i hi
    by_cases small : i < n
    · rw [(corner _ small).1,(corner _ small.le).1]
      simpa only [append,ite_eq_left small] using l.valid i small
    · simp only [append,ite_eq_right small,ite_eq_right (by omega : ¬ i+1 < n),
        show i+1-n = (i-n)+1 by omega]
      exact h.valid _ (by omega)

theorem Path.section_exists (h : Path v w n t) : ∃ r, Section v w n t r := by
  induction h with
  | @single v w p checked =>
    let s : Tape := ⟨fun i ↦ if i = 0 then v else w,fun _ ↦ p,fun i ↦ i*ticks p,fun _ ↦ 0⟩
    refine ⟨s,by decide,rfl,rfl,by simp [s],by simp [s],?_,?_⟩
    · intro i hi
      have e : i = 0 := by omega
      simp [s,e]
    · intro i hi
      have e : i = 0 := by omega
      subst i
      exact checked
  | join _ _ ih jh =>
    obtain ⟨a,l⟩ := ih
    obtain ⟨b,h⟩ := jh
    exact ⟨_,l.join h⟩

theorem Verified.good (valid : Verified n t) : ∃ r : Tape, r.Good n t := by
  obtain ⟨v,w,ini,path⟩ := valid
  obtain ⟨r,H⟩ := path.section_exists
  refine ⟨r,H.positive,H.start,H.stop,?_,?_,H.valid⟩
  · rw [H.first,← K47.Packed.First.epoch_point]
    funext j
    exact congrArg (fun z : ℤ ↦ (z:ℚ)/fine)
      (beq_iff_eq.mp (every_at ini _ (Join.address j).isLt))
  · intro i hi
    exact beq_iff_eq.mpr (H.clock i hi)

end K47N
end
