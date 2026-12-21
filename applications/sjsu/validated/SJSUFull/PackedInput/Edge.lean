/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.PackedInput.Join
public import SJSUFull.Replay.EdgeProof

/-! Force and pair Jacobian tests on packed records. -/

public section
namespace SJSUWords
open SJSUReplay

theorem radial_eq (d : Pair) (r : Interaction) (star : Bool) :
    rad d r.read star = radial d r star := by
  have hs : 330 ≤ 543 := by decide
  have hw : 162 ≤ 543 := by decide
  unfold rad radial
  simp only [Interaction.read,coeffs_checked hs 148,coeffs_checked hw 72,
    coeffs_value hs,coeffs_value hw,first hs 148,first hw 72,Option.getD_some,
    coeffs_slope 543 330 _ (show 149 ≤ 256 by decide),
    coeffs_slope 543 162 _ (show 73 ≤ 256 by decide),Nat.reduceAdd,Bool.and]

theorem interaction_eq (d : Pair) (r : Interaction) (star : Bool) :
    edge d r.read star = interaction d r star := by
  simp only [edge,interaction,radial_eq,Edge.j]
  simp only [Interaction.read,coeffs_checked (show 99 ≤ 383 by decide) 42,
    coeffs_value (show 162 ≤ 543 by decide),Bool.true_and]

theorem interactions_eq (d : Input) (x : Fields) : edges d.read x = interactions d x := by
  simp only [edges,interactions,Jet.pair,Input.read,Input.pair,interaction_eq]

theorem fields_eq {w b : Nat} (h : b ≤ w) (n : Nat) (p : Table) :
    (coded w (rows w b n p)).get = fields w b n p := by
  funext i a
  rw [coded_eq]
  exact coeffs_value h _ _

end SJSUWords
