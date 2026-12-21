/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Fast.Check
public import SJSUFull.PackedInput.Result

/-! Composition with the proof of the physical statement. -/

public section
noncomputable section
namespace SJSUFast
open SJSUReplay SJSUWords

theorem accept_eq (r : PlanarSummary.Row) (u : Vertex) (d : Input) (v : Vertex) :
    accept r u d.read v = check r u d v :=
  (SJSUWords.accept_eq r u d v).trans (check_eq r u d v)

theorem tests : test = check := by
  funext r u d v
  exact check_eq r u d v

theorem path {r : PlanarSummary.Row} {n : Nat} {u v : Vertex}
    (h : Chain check r n u v) : Chain test r n u v := by
  rw [tests]
  exact h

theorem packed {n : Nat} (hp : 0 < n) (hn : n ≤ 10000)
    (h : Path check false n) (g : Path check true n) : Stability n :=
  finish Input.read accept_eq hp hn h g

end SJSUFast
