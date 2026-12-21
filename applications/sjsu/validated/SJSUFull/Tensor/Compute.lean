/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Tensor.Node
public import SJSUFull.Tensor.Edges

/-!
Contract the quadratic tensor with the first input once for each column.
Apply the resulting symmetric matrices to the second input with three
products each. Reuse the six edge contributions for all three planets.
-/

public section
namespace SJSUQuadratic.Tensor.Fast
open SJSUReplay SJSUTaylor
open SJSUReplay.Symmetric (Tri upper applyTri)

@[expose, noinline] def factorPack (g : Series4) (x : Pair) : Tri :=
  let a := Batched.pack 511 (g 0 0)
  let b := Batched.pack 511 (g 0 1)
  let c := Batched.pack 511 (g 1 0)
  let d := Batched.pack 511 (g 1 1)
  let t := b*x 0+c*x 1
  ⟨a*x 0+b*x 1-t,t,c*x 0+d*x 1-t⟩

@[expose, noinline] def edgePack (r : Edge) : Tri :=
  let b := Batched.pack 511 (r.j 0 1)
  ⟨Batched.pack 511 (r.j 0 0)-b,b,Batched.pack 511 (r.j 1 1)-b⟩

@[expose, noinline] def sumPair (f g : Tri) (z y : Pair) : Saved Pair :=
  let a := applyTri f z
  let b := applyTri g y
  tab2 fun k => a.get k*2^96+b.get k

@[expose, noinline] def cost (q : Int) :=
  Symmetric.narrow 511 79 q 142 448 1 (3*10^12)

@[expose] def test (q r : Body → Tri) (s t : Body → Body → Tri)
    (y : Fields) (v : Track) :=
  bindTable (Batched.coded 511 v) fun z =>
    let f := tab3 fun k => sumPair (q k) (r k) (z k) (y k)
    let g := upper fun i k => sumPair (s i k) (t i k) (offset z i k) (offset y i k)
    bindTable g fun a => bindTable f fun b => all2 fun j =>
      bindTable (pairwise fun i k => (a i k).get j) fun l => all3 fun i =>
        SJSUPacked.checked (v i j) 48 99 &&
          cost (Batched.second 511 v i j*2^352 + combine i (fun k => (b k).get j) (l i))

@[expose] def opposite (h : Factors) :=
  all3 fun i => all3 fun k => decide (i = k) || all2 fun a => all2 fun b =>
    decide (Batched.pack 511 (h.pair i k a b) = -Batched.pack 511 (h.pair k i a b))

@[expose] def folded (d : Jet) (h : Factors) (z : Mixed) :=
  let sun := tab3 fun k => edgePack (d.sun k)
  let pair := upper fun i k => edgePack (d.pair i k)
  let frame := tab12 fun i => Batched.coded 511 (d.y i)
  bindTable frame fun u => bindTable sun fun q => bindTable pair fun s => all12 fun i =>
    let f := tab3 fun k => factorPack (h.sun k) ((u i).get k)
    let g := upper fun j k => factorPack (h.pair j k) (offset (u i).get j k)
    bindTable f fun r => bindTable g fun t => all12 fun j =>
      if slotIx j < slotIx i then
        all3 fun k => all2 fun a => decide (z i j k a = z j i k a)
      else
        test q r s t (u j).get (z i j)

@[expose] def checked (d : Jet) (h : Factors) (z : Mixed) :=
  Fast.gravity d h && opposite h && folded d h z

end SJSUQuadratic.Tensor.Fast
