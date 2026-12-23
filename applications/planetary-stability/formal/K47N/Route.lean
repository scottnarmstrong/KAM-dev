/-
Copyright (c) 2026. All rights reserved.
-/
module
public import K47N.Path
public import K47N.Narrow

/-!
# Independently checkable blocks with pinned endpoints

An interval index counts 1/128-year ticks. The clock of a path counts
half ticks. A step checks only its arriving frame, since its departing
frame is the previous step's arriving frame or a block boundary.
-/

@[expose] public section
namespace K47N
open K47.Packed

def next (p : Piece) (v w : Node) : Bool :=
  Shared.frame w && Narrow.positions p v w && Narrow.fields p && Speed.columns p v w

def NextCorrect (test : Evaluation) := ∀ p v w,
  Shared.frame v = true → test p v w = true → Passed p v w ∧ Shared.frame w = true

def decode (s : String) : Node := (Read.node (Read.start s.toUTF8)).1

def accept (test : Evaluation) (i j n : Nat) (v w : Node) (s : ByteArray) : Bool :=
  decide (i < j) && (i != 0 || anchor v) && Shared.frame v &&
    between test n (2*(j-i)) v w s

structure Slice (test : Evaluation) (i j n : Nat) (v w : Node) : Prop where
  dates : i < j
  anchored : i = 0 → anchor v = true
  path : NextCorrect test → Path v w n (2*(j-i))

variable {test : Evaluation} {n m t i j k : Nat} {s : ByteArray} {u v w : Node}

theorem scan_next (ok : NextCorrect test) {stop : Option Node} {c : Read.Cursor}
    (left : Shared.frame v = true) (h : scan test stop n t v c = true) :
    ∃ b, Path v b n t ∧ (∀ r, stop = some r → b = r) := by
  induction n generalizing t v c with
  | zero => simp [scan] at h
  | succ n ih =>
    rw [scan] at h
    obtain ⟨p,a,hp⟩ : ∃ p a, Read.piece c = (p,a) := ⟨_,_,rfl⟩
    obtain ⟨z,b,hz⟩ : ∃ z b, Read.node a = (z,b) := ⟨_,_,rfl⟩
    simp only [hp,hz,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨⟨_,dur⟩,one⟩,more⟩ := h
    by_cases hn : n = 0
    · subst n
      simp only [ite_true,beq_iff_eq,Bool.and_eq_true] at one more
      rw [more.1]
      refine ⟨_,.single (ok p v _ left one).1,?_⟩
      intro r e
      rw [e]
      rfl
    · simp only [hn,ite_false] at one more
      obtain ⟨step,right⟩ := ok p v z left one
      obtain ⟨a,later,e⟩ := ih right more
      have total := Path.join (.single step) later
      rw [Nat.add_comm 1,Nat.add_sub_of_le dur] at total
      exact ⟨_,total,e⟩

theorem accept_sound (h : accept test i j n v w s = true) :
    Slice test i j n v w := by
  simp only [accept,Bool.and_eq_true,decide_eq_true_eq,between] at h
  obtain ⟨⟨⟨lt,atZero⟩,frame⟩,all⟩ := h
  refine ⟨lt,?_,?_⟩
  · intro e
    simpa [e] using atZero
  · intro ok
    obtain ⟨b,p,e⟩ := scan_next ok frame all
    rw [e _ rfl] at p
    exact p

theorem Slice.join (a : Slice test i j n u v) (b : Slice test j k m v w) :
    Slice test i k (n+m) u w := by
  refine ⟨Nat.lt_trans a.dates b.dates,a.anchored,fun ok ↦ ?_⟩
  have p := Path.join (a.path ok) (b.path ok)
  have f := a.dates
  have g := b.dates
  rwa [show 2*(j-i)+2*(k-j) = 2*(k-i) by omega] at p

theorem Slice.verified (a : Slice test 0 j n v w) (ok : NextCorrect test) :
    Verified n (2*j) := by
  exact ⟨_,_,a.anchored rfl,a.path ok⟩

end K47N
end
