/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Ten.EdgeProof
public import SJSUFull.Replay.Assemble
import Mathlib.Tactic.NormNum

/-! Signed coefficient bounds for the two assembled forces. -/

public section
noncomputable section
namespace SJSUReplay.Ten

@[expose] def Forces (d : Jet) :=
  SJSUPacked.Ten.EdgeSums d.x solar d.squares d.family

theorem center_form {d : Jet} (h : SJSUPacked.OnGrid d.x 80 165)
    (hp : Forces d) (i : Body) (a : Axis) :
    Form (centerSum d i a) 158 (2^520) := by
  have hf (j : Body) : Form (gravity d.x (d.sun j) a j) 158 (2^344) :=
    ((Form.of_checked (hp.sun j).radial.weight).mul (loc h j a)).cap (by decide +kernel)
  have hg (k : Body) (ne : i ≠ k) : Form (interaction d.x (d.pair i k) a i k) 158 (2^344) :=
    ((Form.of_checked (hp.pair i k ne).radial.weight).mul (sep h i k a)).cap (by decide +kernel)
  have h₀ := ((Form.twice (n := 78) (h i a)).promote 320).add (combined_form hf hg)
  exact h₀.cap (by decide +kernel)

theorem action_form {y : Nat → Pair} {r : Edge}
    (hr : ∀ i j, SJSUPacked.checked (r.j i j) 46 99 = true)
    (hy : ∀ a, Form (fun w => y w a) 48 (2^106)) (a : Axis) :
    Form (fun w => act (leanTensor r w) a (y w)) 94 (2^212) := by
  have hf (k : Axis) := (Form.of_checked (hr a k)).mul (hy k)
  exact ((hf 0).add (hf 1)).cap (by decide +kernel)

theorem variation_form {d : Jet} (hp : Forces d) (j : Slot)
    (h : SJSUPacked.OnGrid (d.y j) 48 99) (i : Body) (a : Axis) :
    Form (variationSum d j i a) 94 (2^380) := by
  have hf (k : Body) : Form (tangent (d.y j) (d.sun k) a k) 94 (2^212) := by
    apply action_form (y := direct (d.y j) k) (r := d.sun k) (hp.sun k).grid
    exact fun b => (Form.of_checked (h k b)).cap (by decide +kernel)
  have hg (k : Body) (ne : i ≠ k) :
      Form (cross (d.y j) (d.pair i k) a i k) 94 (2^212) := by
    apply action_form (y := relative (d.y j) i k) (r := d.pair i k) (hp.pair i k ne).grid
    exact fun b => ((Form.of_checked (h i b)).sub
      (Form.of_checked (h k b))).cap (by decide +kernel)
  have h₀ := ((Form.twice (n := 46) (h i a)).promote 256).add (combined_form hf hg)
  exact h₀.cap (by decide +kernel)

end SJSUReplay.Ten
end
