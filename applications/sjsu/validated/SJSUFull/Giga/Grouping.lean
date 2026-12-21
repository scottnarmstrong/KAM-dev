/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SJSUFull.Giga.Cover

/-!
Independent checks can expose just their end states and time indices.
Concatenation requires the exact same checkpoint, including the frame.
The extra tolerance is already charged inside the previous block.
-/
public section
namespace SJSUReplay.Giga
open SJSUTaylor

structure Batch (plan : Plan) (rev : Bool) (i j : Nat) (s t : Tick) : Prop where
  positive : i < j
  checks : ∃ x : Nat → Tick, x i = s ∧ x j = t ∧
    ∀ k, i ≤ k → k < j → block plan rev k (x k) (x (k+1)) = true

variable {plan : Plan} {rev : Bool} {i j k n : Nat} {s u t v : Tick}

theorem isolated (h : block plan rev i s t = true) : Batch plan rev i (i+1) s t := by
  let x (k : Nat) := if k = i then s else t
  have a : x i = s := ite_eq_left rfl
  have b : x (i+1) = t := ite_eq_right (by omega)
  refine ⟨by omega,x,a,b,?_⟩
  intro k hk hk'
  rwa [show k = i by omega,a,b]

theorem Batch.append (p : Batch plan rev i j s u) (q : Batch plan rev j k u t) :
    Batch plan rev i k s t := by
  obtain ⟨ij,x,a,b,left⟩ := p
  obtain ⟨jk,y,c,d,right⟩ := q
  let z (l : Nat) := if l < j then x l else y l
  have first (l : Nat) (hl : l ≤ j) : z l = x l := by
    by_cases e : l = j
    · subst l; simp [z,b,c]
    exact ite_eq_left (by omega)
  have second (l : Nat) (hl : j ≤ l) : z l = y l := ite_eq_right (by omega)
  refine ⟨by omega,z,(first i (by omega)).trans a,(second k (by omega)).trans d,?_⟩
  intro l il lk
  by_cases e : l < j
  · rw [first l (by omega),first (l+1) e]
    exact left l il e
  rw [second l (by omega),second (l+1) (by omega)]
  exact right l (by omega) lk

theorem assemble (hn : n ≤ plan.blocks)
    (p : Batch plan false 0 n s t) (q : Batch plan true 0 n u v) :
    ∃ x y, test plan x y n = true := by
  obtain ⟨hp,x,_,_,hp'⟩ := p
  obtain ⟨_,y,_,_,hq'⟩ := q
  exact ⟨x,y,test_iff.mpr ⟨⟨⟨hp,hn⟩,fun i => hp' i (Nat.zero_le i)⟩,
    fun i => hq' i (Nat.zero_le i)⟩⟩

end SJSUReplay.Giga
