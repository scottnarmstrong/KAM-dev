/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Symmetric.Radix
import SJSUFull.Replay.IntervalProof
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-!
Three products evaluate a symmetric two by two matrix on a vector.
The same records suffice for both tests, without any accuracy assumption.
-/

public section
namespace SJSUReplay.Symmetric

open SJSUPacked (diffAux derivative)

theorem slope_eq (c : List Int) (k u : Int) :
    slope k u c = (diffAux k c).foldl (fun p a => 4*p+a) u := by
  induction c generalizing k u with
  | nil => rfl
  | cons a t ih => rw [slope,diffAux,List.foldl_cons,ih]

theorem length_diff (c : List Int) (k : Int) :
    (diffAux k c).length = c.length := by
  induction c generalizing k with
  | nil => rfl
  | cons a t ih => rw [diffAux,List.length_cons,ih,List.length_cons]

theorem closeSlope_eq (c : List Int) (z : Int) :
    closeSlope c z = SJSUReplay.close (derivative c) z := by
  simp only [closeSlope,SJSUReplay.close,derivative,slope_eq,length_diff]

theorem meeting_eq : meeting = SJSUReplay.meeting := by
  funext x n b u v
  simp only [meeting,SJSUReplay.meeting,closeSlope_eq]
  rfl

theorem meet_eq : meet = Ten.meet := by
  funext d u v
  simp only [meet,Ten.meet,meeting_eq]

theorem acc_eq (w : Nat) (k : Int) (c : List Int) :
    acceleration w k c = encode w (diffAux k (diffAux (k+1) c)) := by
  induction c generalizing k with
  | nil => rfl
  | cons a t ih =>
    rw [acceleration,diffAux,diffAux,ih]
    simp only [encode,List.foldr_cons]

theorem second_eq : second = twice := by
  funext l x i a
  unfold second twice derivative
  rw [acc_eq]
  cases (x i a).tail <;> rfl

private theorem tri_eq (r : Edge) (z : Pair) (a : Axis) :
    (applyTri (tri r) z).get a = act (leanTensor r 383) a z := by
  fin_cases a
  · change (encode 383 (r.j 0 0)-encode 383 (r.j 0 1))*z 0 +
      encode 383 (r.j 0 1)*(z 0+z 1) =
      encode 383 (r.j 0 0)*z 0 + encode 383 (r.j 0 1)*z 1
    ring
  · change (encode 383 (r.j 1 1)-encode 383 (r.j 0 1))*z 1 +
      encode 383 (r.j 0 1)*(z 0+z 1) =
      encode 383 (r.j 0 1)*z 0 + encode 383 (r.j 1 1)*z 1
    ring

theorem upper01 {α : Type} (f : Body → Body → α) : (upper f).get 0 1 = f 0 1 := rfl
theorem upper02 {α : Type} (f : Body → Body → α) : (upper f).get 0 2 = f 0 2 := rfl
theorem upper12 {α : Type} (f : Body → Body → α) : (upper f).get 1 2 = f 1 2 := rfl

private theorem tri_pairs (d : Jet) (y : Fields) (a : Axis) :
    let p := (upper fun i k => tri (d.pair i k)).get
    let l := upper fun i k => applyTri (p i k) (offset y i k)
    pairwise (fun i k => (l.get i k).get a) =
    pairwise (fun i k => act (leanTensor (d.pair i k) 383) a (offset y i k)) := by
  simp only [pairwise,upper01,upper02,upper12,tri_eq]

theorem takeUpper {α β : Type} (f : Body → Body → α) (g : (Body → Body → α) → β) :
    bindTable (upper f) g = g (upper f).get := rfl


/-- Matrix-vector products in the original order. -/
@[expose] def rows (test : Int → Bool) (d : Jet) :=
  let sun := tab3 fun i => tensor (d.sun i)
  let pair := tab3 fun i => tab3 fun k => tensor (d.pair i k)
  bindTable sun fun s => bindTable pair fun p => all12 fun j =>
    bindTable (coded 383 (d.y j)) fun y =>
    all2 fun a =>
      let f := tab3 fun i => act (s i).get a (y i)
      let g := pairwise fun i k => act ((p i).get k).get a (offset y i k)
      bindTable g fun l => bindTable f fun h => all3 fun i =>
        test (twice 383 (d.y j) i a*2^256 + combine i h (l i))

variable (test : Int → Bool)

private theorem one_column (d : Jet) (j : Slot) (y : Fields) (a : Axis) :
    let p := (upper fun i k => tri (d.pair i k)).get
    let l := upper fun i k => applyTri (p i k) (offset y i k)
    bindTable (pairwise fun i k => (l.get i k).get a) (fun u => all3 fun i =>
      test (twice 383 (d.y j) i a*2^256 +
        combine i (fun k => (applyTri (tri (d.sun k)) (y k)).get a) (u i))) =
    bindTable (pairwise fun i k => act (leanTensor (d.pair i k) 383) a (offset y i k))
      (fun u => all3 fun i => test (twice 383 (d.y j) i a*2^256 +
        combine i (fun k => act (leanTensor (d.sun k) 383) a (y k)) (u i))) := by
  simp only [tri_pairs,tri_eq]

theorem transport_eq (d : Jet) : transport test d = rows test d := by
  simp only [transport,rows,take3,takeUpper,second_eq]
  apply congrArg all12
  funext j
  apply congrArg (bindTable (coded 383 (d.y j)))
  funext y
  apply congrArg all2
  funext a
  simp only [three_eq,tensor_eq]
  exact one_column test d j y a

end SJSUReplay.Symmetric
