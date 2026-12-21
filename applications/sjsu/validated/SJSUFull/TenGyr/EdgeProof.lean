/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Ten.EdgeProof
public import SJSUFull.TenGyr.Interval
public import SJSUFull.TenGyr.Edges
public import SJSUFull.Replay.EdgeProof
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! The 608-bit calculation passes the weighted tests in the polynomial algebra. -/

public section
noncomputable section
namespace SJSUReplay.TenGyr

theorem rad_pass {d : Nat → Pair} {r : Edge} {star : Bool} (hd : Ten.Located d)
    (h : rad (d 607) r star = true) :
    SJSUPacked.TenGyr.RadiusTest (d 895) r.s r.w solar star := by
  simp only [rad,Ten.bounded_eq,Bool.and_eq_true,decide_eq_true_eq,encode_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩,h8⟩,h9⟩ := h
  refine ⟨h1,h2,h3,h4,h5,?_,?_,h8,?_⟩
  · have H := (Form.of_checked h1).sub hd.square_form
    have e := H.transfer (w := 607) (by decide +kernel) (by decide) h6
    simp only [encode_eq] at e
    exact e
  · unfold SJSUPacked.TenGyr.algebraic SJSUPacked.SumTest.first
    simpa only using h7
  have H := (((Form.of_checked h1).times 2).mul (Form.once (n := 77) h2)).add
    (((Form.once (n := 159) h1).times 3).mul (Form.of_checked h2))
  have e := H.transfer (w := 607) (by decide +kernel) (by decide) h9
  simp only [encode_eq] at e
  exact e

theorem edge_flip (d : Pair) (r : Edge) :
    edge (fun a => -d a) r false = edge d r false := by
  have sq : square (fun a => -d a) = square d := by unfold square; ring
  have fac (i k : Axis) : factor (fun a => -d a) i k = factor d i k := by
    unfold factor
    rw [sq]
    split <;> ring
  simp only [edge,rad,sq,fac]

theorem edge_pass {d : Nat → Pair} {r : Edge} {star : Bool} (hd : Ten.Located d)
    (h : edge (d 607) r star = true) :
    SJSUPacked.TenGyr.EdgeSum (d 895) r.s solar star r.read := by
  simp only [edge,Bool.and_eq_true] at h
  have hr := rad_pass hd h.1
  have each (i k : Axis) (hle : i ≤ k) :
      SJSUPacked.checked (r.j i k) 46 99 = true ∧
      jacobianCost (square (d 607)*encode 607 (r.j i k)*2^96 -
        encode 607 r.w*factor (d 607) i k) = true := by
    have hh := all2_true (all2_true h.2 i) k
    simpa only [Bool.or_eq_true,decide_eq_true_eq,not_lt_of_ge hle,false_or,Ten.bounded_eq,
      Bool.and_eq_true] using hh
  have complete (i k : Axis) :
      SJSUPacked.checked (r.j i k) 46 99 = true ∧
      jacobianCost (square (d 607)*encode 607 (r.j i k)*2^96 -
        encode 607 r.w*factor (d 607) i k) = true := by
    rcases le_total i k with hle | hle
    · exact each i k hle
    rw [r.swap i k, factor_swap (d 607) i k]
    exact each k i hle
  refine ⟨hr,fun i k => (complete i k).1,?_⟩
  intro i k
  have hh := complete i k
  rw [jacobianCost] at hh
  have H := ((hd.square_form.mul (Form.of_checked hh.1)).promote 96).sub
    ((Form.of_checked hr.weight).mul (hd.factor_form i k))
  have e := H.transfer (w := 607) (by decide +kernel) (by decide) hh.2
  simp only [encode_eq] at e
  exact e

theorem edges_pass {d : Jet} (h₀ : SJSUPacked.OnGrid d.x 80 165)
    (h : edges d (coded 607 d.x).get = true) :
    SJSUPacked.TenGyr.EdgeSums d.x solar d.squares d.family := by
  rw [edges,Bool.and_eq_true,coded_eq] at h
  constructor
  · intro i
    rw [← direct_eq]
    exact edge_pass (Ten.loc h₀ i) (all3_true h.1 i)
  let x := fun i => direct d.x i 607
  have each (i k : Body) (hle : i < k) : edge (offset x i k) (d.pair i k) false = true := by
    have hh := all3_true (all3_true h.2 i) k
    simpa only [Bool.or_eq_true,decide_eq_true_eq,not_le_of_gt hle,false_or] using hh
  intro i k ne
  rw [← relative_eq]
  apply edge_pass (Ten.sep h₀ i k)
  change edge (offset x i k) (d.pair i k) false = true
  rcases lt_or_gt_of_ne ne with hik | hki
  · exact each i k hik
  have he : offset x i k = fun a => -offset x k i a := by
    funext a
    simp [offset]
  rw [d.swap i k,he,edge_flip]
  exact each k i hki

end SJSUReplay.TenGyr
end
