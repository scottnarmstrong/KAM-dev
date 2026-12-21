/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Fast.Accel
public import SJSUFull.Fast.Rebase
public import SJSUFull.Fast.Node

/-! A faster Boolean with equality to the public packed test. -/

public section
namespace SJSUFast
open SJSUReplay SJSUWords

theorem check_eq (r : PlanarSummary.Row) (u : Vertex) (d : Input) (v : Vertex) :
    test r u d v = check r u d v := by
  simp only [test,step,check,vertex_eq,join_eq,edges_eq,SJSUWords.dynamics,dynamics,
    SJSUWords.evolution,evolution,position_eq,frame_eq]

theorem one {r : PlanarSummary.Row} {u v : Vertex} (d : Input)
    (h : check r u d v = true) : Chain test r 1 u v :=
  .one d (by rw [check_eq]; exact h)

end SJSUFast
