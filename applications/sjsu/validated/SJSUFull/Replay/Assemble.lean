/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Replay.EdgeProof
import Mathlib.Tactic.Ring

/-! No change in the force or variation tests after narrowing the lanes. -/

public section
namespace SJSUReplay

theorem combined_form {n b : Nat} {f g : Body → Nat → Int} {i : Body}
    (hf : ∀ j, Form (f j) n b) (hg : ∀ j, i ≠ j → Form (g j) n b) :
    Form (fun w => combine i (fun j => f j w) (fun j => g j w)) n (6*(b*2^160)) := by
  have m (j : Body) : (mass j).natAbs ≤ 2^160 := SJSUPacked.mass_size j
  have h := (hf i).promote 160
  have h₀ := h.add ((hf 0).byConst _ (m 0))
  have h₁ := h₀.add ((hf 1).byConst _ (m 1))
  have h₂ := h₁.add ((hf 2).byConst _ (m 2))
  have h₃ := h₂.add ((hg _ (SJSUPacked.ne_other i)).byConst _ (m (SJSUPacked.other i)))
  have h₄ := h₃.add ((hg _ (SJSUPacked.ne_last i)).byConst _ (m (SJSUPacked.last i)))
  simp only [max_self] at h₄
  apply h₄.cap
  exact le_of_eq (by ring)

@[expose] def gravity (x : Track) (p : Edge) (a : Axis) (i : Body) (w : Nat) :=
  encode w p.w * direct x i w a
@[expose] def interaction (x : Track) (p : Edge) (a : Axis) (i k : Body) (w : Nat) :=
  encode w p.w * relative x i k w a

@[expose] def centerSum (d : Jet) (i : Body) (a : Axis) (w : Nat) :=
  twice w d.x i a * 2^320 +
  combine i (fun j => gravity d.x (d.sun j) a j w)
    (fun k => interaction d.x (d.pair i k) a i k w)

@[expose] def Forces (d : Jet) :=
  SJSUPacked.SumTest.EdgeSums d.x solar d.squares d.family

theorem center_form {d : Jet} (h : SJSUPacked.OnGrid d.x 74 165)
    (hp : Forces d) (i : Body) (a : Axis) :
    Form (centerSum d i a) 146 (2^520) := by
  have hf (j : Body) : Form (gravity d.x (d.sun j) a j) 146 (2^344) :=
    ((Form.of_checked (hp.sun j).radial.weight).mul (loc h j a)).cap (by decide +kernel)
  have hg (k : Body) (ne : i ≠ k) : Form (interaction d.x (d.pair i k) a i k) 146 (2^344) :=
    ((Form.of_checked (hp.pair i k ne).radial.weight).mul (sep h i k a)).cap (by decide +kernel)
  have h₀ := ((Form.twice (n := 72) (h i a)).promote 320).add (combined_form hf hg)
  exact h₀.cap (by decide +kernel)

@[expose] def leanTensor (r : Edge) (w : Nat) : Tensor :=
  fun i j => encode w (r.j i j)

theorem action_form {y : Nat → Pair} {r : Edge}
    (hr : ∀ i j, SJSUPacked.checked (r.j i j) 42 99 = true)
    (hy : ∀ a, Form (fun w => y w a) 44 (2^106)) (a : Axis) :
    Form (fun w => act (leanTensor r w) a (y w)) 86 (2^212) := by
  have hf (k : Axis) := (Form.of_checked (hr a k)).mul (hy k)
  exact ((hf 0).add (hf 1)).cap (by decide +kernel)

@[expose] def tangent (x : Track) (p : Edge) (a : Axis) (i : Body) (w : Nat) :=
  act (leanTensor p w) a (direct x i w)
@[expose] def cross (x : Track) (p : Edge) (a : Axis) (i k : Body) (w : Nat) :=
  act (leanTensor p w) a (relative x i k w)

@[expose] def variationSum (d : Jet) (j : Slot) (i : Body) (a : Axis) (w : Nat) :=
  twice w (d.y j) i a * 2^256 +
  combine i (fun k => tangent (d.y j) (d.sun k) a k w)
    (fun k => cross (d.y j) (d.pair i k) a i k w)

theorem variation_form {d : Jet} (hp : Forces d) (j : Slot)
    (h : SJSUPacked.OnGrid (d.y j) 44 99) (i : Body) (a : Axis) :
    Form (variationSum d j i a) 86 (2^380) := by
  have hf (k : Body) : Form (tangent (d.y j) (d.sun k) a k) 86 (2^212) := by
    apply action_form (y := direct (d.y j) k) (r := d.sun k) (hp.sun k).grid
    exact fun b => (Form.of_checked (h k b)).cap (by decide +kernel)
  have hg (k : Body) (ne : i ≠ k) :
      Form (cross (d.y j) (d.pair i k) a i k) 86 (2^212) := by
    apply action_form (y := relative (d.y j) i k) (r := d.pair i k) (hp.pair i k ne).grid
    exact fun b => ((Form.of_checked (h i b)).sub
      (Form.of_checked (h k b))).cap (by decide +kernel)
  have h₀ := ((Form.twice (n := 42) (h i a)).promote 256).add (combined_form hf hg)
  exact h₀.cap (by decide +kernel)

end SJSUReplay
