/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Fast.RowNorm
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-! Linearity of row encoding and its use for matrix multiplication. -/

public section
namespace SJSUFast
open SJSUReplay

theorem packAdd (u v : Point) :
    packRow (fun j => u j + v j) = packRow u + packRow v := by
  unfold packRow
  generalize slots = l
  induction l with
  | nil => simp [encode]
  | cons j l ih =>
    simp only [List.map_cons,encode_cons,ih]
    ring

theorem packMul (a : Int) (u : Point) :
    packRow (fun j => a*u j) = a * packRow u := by
  unfold packRow
  generalize slots = l
  induction l with
  | nil => simp [encode]
  | cons j l ih =>
    simp only [List.map_cons,encode_cons,ih]
    ring

theorem packSub (u v : Point) :
    packRow (fun j => u j - v j) = packRow u - packRow v := by
  have h : (fun j => u j - v j) = fun j => u j + (-1)*v j := by
    funext j
    rw [neg_one_mul,sub_eq_add_neg]
  rw [h,packAdd,packMul,neg_one_mul,sub_eq_add_neg]

theorem packIdentity (i : Slot) :
    packRow (fun j => if i = j then 2^128 else 0) = identity i := by
  rcases i with ⟨a,b,c⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide +kernel

theorem packResidual (x : Vertex) (i : Slot) :
    packRow (SJSUReplay.residual x i) = identity i - product (x.inv i) x.f := by
  unfold SJSUReplay.residual product
  rw [packSub,packIdentity]
  simp only [sum12,sum2,sum3,packAdd,packMul]

end SJSUFast
