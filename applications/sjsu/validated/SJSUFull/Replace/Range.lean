/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Replace.Replay

/-!
Each block can have its own kind of proof. Replacing it leaves all other
blocks untouched if its two prescribed vertices are unchanged.
-/

public section
noncomputable section
namespace SJSUReplace
open SJSUReplay

@[expose] def Range (rev : Bool) (x : Nat → Vertex) (j k : Nat) :=
  ∀ i, j ≤ i → i < k → Block rev i (x i) (x (i+1))

variable {α : Type} {v : α → Vertex} {rev : Bool}
variable {f : Nat → α} {x y : Nat → Vertex} {i j k n : Nat}

theorem ofChecked (h : SJSUFlex.Checked v rev f j k) : Range rev (v ∘ f) j k := by
  intro t ht hk
  obtain ⟨_,checked⟩ := h t ht hk
  exact fromRun checked

theorem single (h : Block rev i (x i) (x (i+1))) : Range rev x i (i+1) := by
  intro t ht hk
  rwa [show t = i by omega]

theorem Range.append (h : Range rev x i j) (g : Range rev x j k) : Range rev x i k := by
  intro t ht hk
  by_cases hlt : t < j
  · exact h t ht hlt
  exact g t (by omega) hk

theorem Range.change (h : Range rev x i j) (e : ∀ t, i ≤ t → t ≤ j → x t = y t) :
    Range rev y i j := by
  intro t ht hk
  rw [← e t ht hk.le,← e (t+1) (by omega) hk]
  exact h t ht hk

theorem Range.replay (h : Range rev x i j) :
    SJSUFlex.Checked (fun z : Cursor => z.2) rev (fun k => (0,x k)) i j := by
  intro k hk hj
  obtain ⟨a,ok⟩ := (h k hk hj).run
  exact ⟨(record a).propose,ok⟩

structure Both (x y : Nat → Vertex) (n : Nat) : Prop where
  forward : Range false x 0 n
  backward : Range true y 0 n

theorem Both.accepted (h : Both x y n) (hp : 0 < n) :
    ∃ a b, (SJSUFlex.tagged (fun z : Cursor => z.2)).Accepted a b n :=
  SJSUFlex.assembled hp h.forward.replay h.backward.replay

end SJSUReplace
end
