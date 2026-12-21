/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.PackedInput.Edge

/-!
Test the accelerations of the centre and of each column of the frame.
The comparison with the list version includes every endpoint and every edge.
-/

public section
namespace SJSUWords
open SJSUReplay

theorem dynamics_eq (d : Input) (x : Fields) : state d.read x = dynamics d x := by
  simp only [state,dynamics,Jet.pair,Input.pair,Input.read,Interaction.read,SJSUReplay.twice,
    rows,coeffs_value (show 162 ≤ 543 by decide),coeffs_accel 543 165 _ (show 75 ≤ 256 by decide)]

theorem jacobian_eq (r : Interaction) : (tensor r.read).get = jacobian r := by
  funext i k
  simp only [tensor,bindTable,two_eq,jacobian,Interaction.j,Edge.j,Interaction.read,
    coeffs_value (show 99 ≤ 383 by decide)]

theorem matrix_eq (r : Interaction) : tensor r.read = matrix r := by
  rw [matrix,← jacobian_eq]
  rfl

theorem column_eq (p : Table) : coded 383 (rows 383 99 45 p) = column p := by
  rw [column,← fields_eq (by decide : 99 ≤ 383)]
  rfl

theorem evolution_eq (d : Input) : transport d.read = evolution d := by
  simp only [transport,evolution,Input.read,column_eq,Jet.pair,Input.pair,matrix_eq,
    SJSUReplay.twice,rows,coeffs_accel 383 99 _ (show 45 ≤ 256 by decide)]

theorem step_eq (d : Input) (u v : Vertex) : interval d.read u v = step d u v := by
  simp only [interval,step,joins_eq,interactions_eq,dynamics_eq,evolution_eq]
  rw [show (coded 543 d.read.x).get = fields 543 165 75 d.x from
    fields_eq (by decide : 165 ≤ 543) 75 d.x]

theorem accept_eq (r : PlanarSummary.Row) (u : Vertex) (d : Input) (v : Vertex) :
    accept r u d.read v = test r u d v := by
  rw [accept,test,step_eq]

end SJSUWords
