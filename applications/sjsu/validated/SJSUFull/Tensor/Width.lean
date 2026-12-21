/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Tensor.Local
import Mathlib.Tactic.NormNum

/-!
The second equation needs fewer bits per coefficient than the cleared
gravity identities. Bound the total size before transferring its test
from 512-bit to 896-bit slots.
-/

public section
namespace SJSUQuadratic.Tensor.Fast
open SJSUReplay

@[expose] def eval4 (w : Nat) (h : Series4) (x y : Pair) (a : Axis) :=
  encode w (h 0 a)*(x 0*y 0) +
    encode w (if a = 0 then h 0 1 else h 1 0)*(x 0*y 1+x 1*y 0) +
    encode w (h 1 a)*(x 1*y 1)

@[expose] def model (d : Jet) (h : Factors) (u v z : Track) (i : Body) (a : Axis)
    (w : Nat) :=
  let lin := combine i (fun k => tangent z (d.sun k) a k w)
    (fun k => SJSUReplay.cross z (d.pair i k) a i k w)
  let mix := combine i (fun k => eval4 w (h.sun k) (direct u k w) (direct v k w) a)
    (fun k => eval4 w (h.pair i k) (relative u i k w) (relative v i k w) a)
  twice w z i a*2^352 + lin*2^96 + mix

theorem form4 {g : Series4} {x y : Nat → Pair}
    (hg : ∀ i j, SJSUPacked.checked (g i j) 46 99 = true)
    (hx : ∀ i, Form (fun w => x w i) 48 (2^106))
    (hy : ∀ i, Form (fun w => y w i) 48 (2^106)) (a : Axis) :
    Form (fun w => eval4 w g (x w) (y w) a) 142 (2^322) := by
  have mid (i j : Axis) := (Form.of_checked (hg i j)).mul
    (((hx 0).mul (hy 1)).add ((hx 1).mul (hy 0)))
  have total (i j : Axis) :=
    (((Form.of_checked (hg 0 a)).mul ((hx 0).mul (hy 0))).add (mid i j)).add
      ((Form.of_checked (hg 1 a)).mul ((hx 1).mul (hy 1)))
  by_cases ha : a = 0
  · simp only [eval4,ite_eq_left ha]
    exact (total 0 1).cap (by decide +kernel)
  simp only [eval4,ite_eq_right ha]
  exact (total 1 0).cap (by decide +kernel)

variable {d : Jet} {h : Factors} {x y z : Track}
variable (px : SJSUPacked.OnGrid x 48 99) (py : SJSUPacked.OnGrid y 48 99)
variable (pz : SJSUPacked.OnGrid z 48 99)
variable (hp : Giga.Forces d) (ok : factors d h = true)
include px py pz hp ok

theorem model_bound (i : Body) (a : Axis) :
    Form (model d h x y z i a) 142 (2^490) := by
  have hf (k : Body) : Form (tangent z (d.sun k) a k) 94 (2^212) := by
    apply Ten.action_form (y := direct z k) (r := d.sun k) (hp.sun k).grid
    exact fun b => (Form.of_checked (pz k b)).cap (by decide +kernel)
  have hg (k : Body) (ne : i ≠ k) : Form (SJSUReplay.cross z (d.pair i k) a i k) 94 (2^212) := by
    apply Ten.action_form (y := relative z i k) (r := d.pair i k) (hp.pair i k ne).grid
    exact fun b => ((Form.of_checked (pz i b)).sub
      (Form.of_checked (pz k b))).cap (by decide +kernel)
  have hs (k : Body) :
      Form (fun w => eval4 w (h.sun k) (direct x k w) (direct y k w) a) 142 (2^322) := by
    apply form4 (x := direct x k) (y := direct y k) ((factor_grids ok).1 k)
    · exact fun b => (Form.of_checked (px k b)).cap (by decide +kernel)
    exact fun b => (Form.of_checked (py k b)).cap (by decide +kernel)
  have ht (k : Body) (ne : i ≠ k) :
      Form (fun w => eval4 w (h.pair i k) (relative x i k w) (relative y i k w) a)
        142 (2^322) := by
    apply form4 (x := relative x i k) (y := relative y i k) ((factor_grids ok).2 i k ne)
    · exact fun b => ((Form.of_checked (px i b)).sub
        (Form.of_checked (px k b))).cap (by decide +kernel)
    exact fun b => ((Form.of_checked (py i b)).sub
      (Form.of_checked (py k b))).cap (by decide +kernel)
  have h₀ := ((Form.twice (n := 46) (pz i a)).promote 352).add
    ((combined_form hf hg).promote 96)
  exact (h₀.add (combined_form hs ht)).cap (by decide +kernel)

theorem restore (i : Body) (a : Axis)
    (h₀ : weighted 511 (model d h x y z i a 511) 142 448 1 (3*10^12) = true) :
    entry d h x y z i a = true := by
  have e := (model_bound px py pz hp ok i a).transfer (w := 511)
    (by decide +kernel) (by decide) (e := 448) (num := 1) (den := 3*10^12) h₀
  simp only [model,tangent,SJSUReplay.cross,act,leanTensor,eval4,twice,direct,
    relative,encode_eq] at e
  simp only [entry,columnCost,cost_eq,stored,response,crossTerm,offset,digits_eq]
  exact e

end SJSUQuadratic.Tensor.Fast
