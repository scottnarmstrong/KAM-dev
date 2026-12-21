/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Tensor.Wire
public import SJSUFull.Tensor.Compute

/-!
Run the two streams in lockstep. Each step uses the same proposed polynomial
for the position and first variation in both differential equations.
Only an endpoint divisible by 10,000 can use the Giga restart tolerance.
-/

public section
namespace SJSUQuadratic.Tensor
open SJSUTaylor SJSUReplay

@[expose] def pass (u : PointData) (d : SJSUFeed.Sample) (e : Extra) :=
  same u.z (left e.z) &&
    Batched.interval Symmetric.long d.poly u.v (observe d.stop) &&
    Fast.checked d.poly e.h e.z

@[expose] def ends (j : Nat) (d : SJSUFeed.Sample) (e : Extra) (t : Pin) :=
  near (right e.z) t.z &&
    (decide (d.stop = t.tick) ||
      decide (j%10000 = 0) && Giga.nearby (observe d.stop) t.data.v)

namespace Limits
variable (p : Limits)

@[expose] def walk (a b : ByteArray) (t : Pin) (j : Nat) :
    Nat → Nat → Nat → PointData → Bool
  | 0, _, _, _ => false
  | n+1, x, y, u =>
    match SJSUFeed.decode a x, decode b y with
    | some d, some e =>
      if pass u d e then
        if n = 0 then
          decide (d.offset = a.size) && decide (e.offset = b.size) && ends j d e t
        else
          let v : PointData := ⟨observe d.stop,right e.z⟩
          p.good v && walk a b t j n d.offset e.offset v
      else false
    | _, _ => false

@[expose] def check (rev : Bool) (i n : Nat) (u v : Pin) (a b : ByteArray) :=
  p.good u.data && p.good v.data && (decide (i ≠ 0) || Ten.origin rev u.data.v) &&
    p.walk a b v (i+n) n 0 0 u.data

end Limits
end SJSUQuadratic.Tensor
