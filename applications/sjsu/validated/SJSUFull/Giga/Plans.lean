/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SJSUFull.Ten.Vertex

/-!
Numerical settings for a stricter test. The step size and storage grids
are unchanged. A plan selects the horizon and the maximum inverse row
sum. Neither the frame nor the accuracy of any proposed data is assumed.
-/

public section
namespace SJSUReplay.Giga

structure Plan where
  blocks : Nat
  peak : Nat
  deriving Repr

@[expose] def hundred : Plan := ⟨40000,1100000000⟩
@[expose] def billion : Plan := ⟨400000,11000000000⟩

@[expose] def vertex (p : Plan) (v : Vertex) : Bool :=
  decide (v.b ≤ 6*2^96) && decide (v.p ≤ p.peak*2^32) &&
  invertible v && all3 fun i => Ten.observation v.z i (v.obs i)

@[expose] def nearby (a b : Vertex) : Bool :=
  all12 fun i => decide ((a.z i-b.z i).natAbs ≤ 2^30) &&
    all12 fun j => decide ((a.f i j-b.f i j).natAbs ≤ 2^34)

end SJSUReplay.Giga
