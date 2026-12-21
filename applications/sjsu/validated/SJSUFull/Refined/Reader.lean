/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Batched.Tests

/-!
For the ten-billion-year tests the earlier reader discards the proposed
squared distances and weights. Here the same two fields jointly supply
one high-precision weight. Compute the squared distance from the state.
Every polynomial still has to pass the ten-billion-year interval tests.
-/

public section
namespace SJSUReplay.Refined

/-- The decoder has already shifted the high part by 160 bits. -/
@[expose, noinline] def read (d : Pair) (r : Edge) : Edge :=
  ⟨(TenGyr.coefficients (square d)).toList, List.zipWith (· + ·) r.s r.w, r.jac⟩

@[expose, noinline] def refine (d : Jet) : Jet :=
  let x := (Batched.coded 607 d.x).get
  let f := tab3 fun i => read (x i) (d.sun i)
  let u := read (offset x 0 1) (d.pair 0 1)
  let v := read (offset x 0 2) (d.pair 0 2)
  let w := read (offset x 1 2) (d.pair 1 2)
  ⟨d.x,d.y,f.get,fun i k => if i = 0 then if k = 1 then u else v else w⟩

end SJSUReplay.Refined

namespace SJSUFeed.Refined
open SJSUReplay

@[expose] def rules : Rules :=
  { SJSUFeed.tenGyr with interval :=
    fun d => SJSUReplay.Batched.interval SJSUReplay.Symmetric.tenGyr (SJSUReplay.Refined.refine d) }

end SJSUFeed.Refined
