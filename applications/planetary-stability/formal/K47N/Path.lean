/-
Copyright (c) 2026. All rights reserved.
-/
module
public import K47N.Read
public import K47.Step0

/-!
# Finite paths checked with compiled integer arithmetic

A path records consecutive vertices in the same frame and an exact
duration in units of 1/2048 year. Appending two paths requires equality
of the entire middle vertex. The proof of the append operation calls
no numerical evaluator.
-/

@[expose] public section
namespace K47N
open K47.Packed K47.Log

def ticks (p : Piece) := if p.half then 1 else 2

inductive Path : Node → Node → Nat → Nat → Prop
  | single {v w p} (h : Passed p v w) : Path v w 1 (ticks p)
  | join {u v w n m t d} (a : Path u v n t) (b : Path v w m d) : Path u w (n+m) (t+d)

abbrev Evaluation := Piece → Node → Node → Bool

def Correct (test : Evaluation) := ∀ p v w, test p v w = true → Passed p v w

theorem direct : Correct Shared.verify := by
  intro p v w h
  rw [Shared.verify_eq] at h
  exact sound h

def anchor (v : Node) : Bool :=
  every (fun i ↦ v.state i == First.left.state i) 24

def scan (test : Evaluation) (stop : Option Node) : Nat → Nat → Node → Read.Cursor → Bool
  | 0, _, _, _ => false
  | n+1, t, v, s =>
    let (p,a) := Read.piece s
    let (endNode,b) := Read.node a
    let w := if n = 0 then stop.getD endNode else endNode
    b.ok && decide (ticks p ≤ t) && test p v w &&
      (if n = 0 then t == ticks p && Read.finish b
       else scan test stop n (t-ticks p) w b)

def hint (test : Evaluation) (n t : Nat) (s : ByteArray) : Bool :=
  let (v,c) := Read.node (Read.start s)
  scan test none n t v c

def fromEpoch (test : Evaluation) (n t : Nat) (s : ByteArray) : Bool :=
  let (v,c) := Read.node (Read.start s)
  anchor v && scan test none n t v c

/-- Pin both ends independently. The repeated endpoint words in the hint
are skipped. The step checks must join to the prescribed endpoints. -/
def between (test : Evaluation) (n t : Nat) (v w : Node) (s : ByteArray) : Bool :=
  scan test (some w) n t v (Read.node (Read.start s)).2

variable {test : Evaluation} {n t : Nat} {s : ByteArray} {v w : Node}

theorem scan_sound (check : Correct test) {stop : Option Node} {c : Read.Cursor}
    (h : scan test stop n t v c = true) :
    ∃ b, Path v b n t ∧ (∀ r, stop = some r → b = r) := by
  induction n generalizing t v c with
  | zero => simp [scan] at h
  | succ n ih =>
    rw [scan] at h
    obtain ⟨p,a,hp⟩ : ∃ p a, Read.piece c = (p,a) := ⟨_,_,rfl⟩
    obtain ⟨u,b,hu⟩ : ∃ u b, Read.node a = (u,b) := ⟨_,_,rfl⟩
    simp only [hp,hu,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨⟨_,dur⟩,ok⟩,more⟩ := h
    by_cases hn : n = 0
    · subst n
      simp only [ite_true,beq_iff_eq,Bool.and_eq_true] at ok more
      rw [more.1]
      refine ⟨_,.single (check p v _ ok),?_⟩
      intro r e
      rw [e]
      rfl
    · simp only [hn,ite_false] at ok more
      obtain ⟨z,later,e⟩ := ih more
      have total := Path.join (.single (check p v u ok)) later
      rw [Nat.add_comm 1,Nat.add_sub_of_le dur] at total
      exact ⟨z,total,e⟩

theorem hint_sound (check : Correct test) (h : hint test n t s = true) :
    ∃ v w, Path v w n t := by
  obtain ⟨z,p,_⟩ := scan_sound check (stop := none) (c := (Read.node (Read.start s)).2)
    (v := (Read.node (Read.start s)).1) (n := n) (t := t) h
  exact ⟨_,z,p⟩

def Verified (n t : Nat) : Prop := ∃ v w, anchor v = true ∧ Path v w n t

theorem epoch_sound (check : Correct test) (h : fromEpoch test n t s = true) :
    Verified n t := by
  unfold fromEpoch at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨z,p,_⟩ := scan_sound check h.2
  exact ⟨_,z,h.1,p⟩

theorem between_sound (check : Correct test) (h : between test n t v w s = true) :
    Path v w n t := by
  unfold between at h
  obtain ⟨b,p,e⟩ := scan_sound check h
  rw [e _ rfl] at p
  exact p

end K47N
end
