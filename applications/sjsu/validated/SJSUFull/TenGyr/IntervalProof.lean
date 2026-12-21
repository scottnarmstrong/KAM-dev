/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.TenGyr.Local
public import SJSUFull.TenGyr.Assembly
public import SJSUFull.Replay.IntervalProof
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Soundness of the arithmetic on a full quarter year. -/

public section
noncomputable section
namespace SJSUReplay.TenGyr

theorem state_pass {d : Jet} (h₀ : SJSUPacked.OnGrid d.x 80 165) (hp : Forces d)
    (h : state d (coded 607 d.x).get = true) :
    ∀ i a, SJSUPacked.TenGyr.positionSum d.x d.family SJSUPacked.massesI i a = true := by
  intro i a
  rw [state,coded_eq] at h
  have ha := all2_true h a
  rw [takePairs, take3] at ha
  case h =>
    intro i k
    rw [d.swap i k]
    ring
  have hh := all3_true ha i
  have e := (center_form h₀ hp i a).transfer (w := 607) (by decide +kernel) (by decide)
    (e := 512) (num := 1) (den := 10^46) hh
  simp only [centerSum,gravity,interaction,direct_eq,relative_eq,twice,encode_eq] at e
  exact e

theorem transport_pass {d : Jet} (h₀ : ∀ j, SJSUPacked.OnGrid (d.y j) 48 99)
    (hp : Forces d) (h : transport d = true) :
    ∀ j i a, SJSUPacked.TenGyr.tangentSum (d.y j) d.family SJSUPacked.massesI i a = true := by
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
    (by decide) (e := 352) (num := 1) (den := 10^24) hh
  simp only [variationSum,tangent,cross,direct_eq,relative_eq,action_eq,twice,encode_eq] at e
  exact e

theorem interval_pass {d : Jet} {u v : Vertex} (h : interval d u v = true) :
    SJSUPacked.Ten.Connections d.x d.y u.read v.read ∧
      SJSUPacked.TenGyr.Probes solar SJSUPacked.massesI d.x d.y d.family d.squares := by
  simp only [interval,Bool.and_eq_true] at h
  obtain ⟨⟨⟨hm,he⟩,hs⟩,ht⟩ := h
  have link := Ten.meet_pass hm
  have hx := meet_grid link.center
  have hy := fun j => meet_grid (link.frame j)
  have hp := edges_pass hx he
  refine ⟨link,?_⟩
  exact ⟨hx,hy,hp,state_pass hx hp hs,transport_pass hy hp ht⟩

end SJSUReplay.TenGyr
end
