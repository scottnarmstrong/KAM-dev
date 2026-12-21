/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Replay.Assemble
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-! The two force checks give the weighted alternative in EitherStep. -/

public section
namespace SJSUReplay

theorem take3 {α β : Type} (f : Body → α) (g : (Body → α) → β) :
    bindTable (tab3 f) g = g f := by
  rw [bindTable, three_eq]

theorem takeCoded {β : Type} (x : Track) (l : Nat) (g : Fields → β) :
    bindTable (coded l x) g = g (fun i => direct x i l) := by
  rw [bindTable,coded_eq]

theorem tensor_eq (p : Edge) : (tensor p).get = leanTensor p 383 := by
  simp only [tensor,bindTable,two_eq]
  rfl

theorem action_eq (p : Edge) (a : Axis) (z : Pair) :
    act (leanTensor p 895) a z = SJSUPacked.actionI p.j a z := by
  simp only [act,leanTensor,encode_eq]
  rfl

theorem takePairs {g : Body → Body → Int} (h : ∀ i k, g i k = -g k i)
    (f : (Body → Body → Int) → Bool) : bindTable (pairwise g) f = f g := by
  have diag (i : Body) : g i i = 0 := by
    have := h i i
    omega
  have e : (pairwise g).get = g := by
    funext i k
    fin_cases i <;> fin_cases k
    · exact (diag 0).symm
    · rfl
    · rfl
    · exact (h 1 0).symm
    · exact (diag 1).symm
    · rfl
    · exact (h 2 0).symm
    · exact (h 2 1).symm
    · exact (diag 2).symm
  rw [bindTable,e]

theorem state_pass {d : Jet} (h₀ : SJSUPacked.OnGrid d.x 74 165) (hp : Forces d)
    (h : state d (coded 543 d.x).get = true) :
    ∀ i a, SJSUPacked.SumTest.positionSum d.x d.family SJSUPacked.massesI i a = true := by
  intro i a
  rw [state,coded_eq] at h
  have ha := all2_true h a
  rw [takePairs, take3] at ha
  case h =>
    intro i k
    rw [d.swap i k]
    ring
  have hh := all3_true ha i
  have e := (center_form h₀ hp i a).transfer (w := 543) (by decide +kernel) (by decide)
    (e := 480) (num := 5) (den := 10^34) hh
  simp only [centerSum,gravity,interaction,direct_eq,relative_eq,twice,encode_eq] at e
  exact e

theorem transport_pass {d : Jet} (h₀ : ∀ j, SJSUPacked.OnGrid (d.y j) 44 99)
    (hp : Forces d) (h : transport d = true) :
    ∀ j i a, SJSUPacked.SumTest.tangentSum (d.y j) d.family SJSUPacked.massesI i a = true := by
  intro j i a
  rw [transport] at h
  simp only [take3] at h
  have hj := all12_true h j
  rw [takeCoded] at hj
  have ha := all2_true hj a
  simp only [three_eq,tensor_eq] at ha
  rw [takePairs] at ha
  case h =>
    intro i k
    rw [d.swap i k]
    unfold act offset
    ring
  have hh := all3_true ha i
  simp only [transportCost] at hh
  have e := (variation_form hp j (h₀ j) i a).transfer (w := 383) (by decide +kernel)
    (by decide) (e := 352) (num := 9) (den := 10^18) hh
  simp only [variationSum,tangent,cross,direct_eq,relative_eq,action_eq,twice,encode_eq] at e
  exact e

theorem interval_pass {d : Jet} {u v : Vertex} (h : interval d u v = true) :
    SJSUPacked.EitherStep d.data u.read v.read := by
  simp only [interval,Bool.and_eq_true] at h
  obtain ⟨⟨⟨hm,he⟩,hs⟩,ht⟩ := h
  have link := meet_pass hm
  have hx := meet_grid link.center
  have hy := fun j => meet_grid (link.frame j)
  have hp := edges_pass hx he
  refine ⟨link,Or.inr ⟨d.squares,?_⟩⟩
  exact ⟨hx,hy,hp,state_pass hx hp hs,transport_pass hy hp ht⟩

end SJSUReplay
