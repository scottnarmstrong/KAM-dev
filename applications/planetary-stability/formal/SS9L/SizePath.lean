/-
Copyright (c) 2026. All rights reserved.
-/
module
public import SS9L.Robust
public import SS9L.SizeRead

/-!
# Consecutive checks with a measurement at each start
-/
@[expose] public section
namespace SS9L.Size
open SS9.Wide

def test (p : Piece) (v w : Node) : Bool :=
  AxisRead.test v && Robust.test p v w

inductive Sampled : Node → Node → Nat → Nat → Prop
  | one {v w p} (read : AxisRead.test v = true) (h : Passed p v w) : Sampled v w 1 (ticks p)
  | join {u v w n m t d} (a : Sampled u v n t) (b : Sampled v w m d) : Sampled u w (n+m) (t+d)

structure Part (i j n : Nat) (v w : Node) : Prop where
  dates : i < j
  anchored : i = 0 → anchor v = true
  path : NextCorrect Bulk.test → Sampled v w n (2*(j-i))

variable {n m t i j k : Nat} {s : ByteArray} {u v w : Node}

theorem checked (ok : NextCorrect Bulk.test) {stop : Option Node} {c : Read.Cursor}
    (left : Shared.frame v = true) (h : scan test stop n t v c = true) :
    ∃ b, Sampled v b n t ∧ (∀ r, stop = some r → b = r) := by
  induction n generalizing t v c with
  | zero => simp [scan] at h
  | succ n ih =>
    rw [scan] at h
    obtain ⟨p,a,hp⟩ : ∃ p a, Read.piece c = (p,a) := ⟨_,_,rfl⟩
    obtain ⟨z,b,hz⟩ : ∃ z b, Read.node a = (z,b) := ⟨_,_,rfl⟩
    simp only [hp,hz,test,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨⟨_,dur⟩,read,one⟩,more⟩ := h
    by_cases hn : n = 0
    · subst n
      simp only [ite_true,beq_iff_eq,Bool.and_eq_true] at one more
      rw [more.1]
      refine ⟨_,.one read (Robust.correct ok p v _ left one).1,?_⟩
      intro r e
      rw [e]
      rfl
    · simp only [hn,ite_false] at one more
      obtain ⟨step,right⟩ := Robust.correct ok p v z left one
      obtain ⟨a,later,e⟩ := ih right more
      have total := Sampled.join (.one read step) later
      rw [Nat.add_comm 1,Nat.add_sub_of_le dur] at total
      exact ⟨_,total,e⟩

theorem accepted (h : accept test i j n v w s = true) : Part i j n v w := by
  simp only [accept,Bool.and_eq_true,decide_eq_true_eq,between] at h
  obtain ⟨⟨⟨lt,atZero⟩,frame⟩,all⟩ := h
  refine ⟨lt,?_,?_⟩
  · intro e
    simpa [e] using atZero
  · intro ok
    obtain ⟨b,p,e⟩ := checked ok frame all
    rw [e _ rfl] at p
    exact p

theorem Part.join (a : Part i j n u v) (b : Part j k m v w) :
    Part i k (n+m) u w := by
  refine ⟨Nat.lt_trans a.dates b.dates,a.anchored,fun ok ↦ ?_⟩
  have p := Sampled.join (a.path ok) (b.path ok)
  have f := a.dates
  have g := b.dates
  rwa [show 2*(j-i)+2*(k-j) = 2*(k-i) by omega] at p

theorem Sampled.forget (h : Sampled v w n t) : Path v w n t := by
  induction h with
  | one _ a => exact .single a
  | join _ _ a b => exact .join a b

theorem Part.slice (a : Part i j n v w) : Slice Bulk.test i j n v w :=
  ⟨a.dates,a.anchored,fun ok ↦ (a.path ok).forget⟩

end SS9L.Size
end
