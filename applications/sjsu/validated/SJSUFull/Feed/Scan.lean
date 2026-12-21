/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Feed.Read
public import SJSUFull.Giga.Run

/-!
Run the two original acceptance tests on outside suggestions.
Any stage may reject. The larger endpoint allowance is available
only at a global multiple of ten thousand quarter years.
-/

public section
namespace SJSUFeed
open SJSUTaylor SJSUReplay

structure Rules where
  vertex : Vertex → Bool
  interval : Jet → Vertex → Vertex → Bool
  nearby : Vertex → Vertex → Bool

@[expose] def ten : Rules := ⟨Ten.vertex,Ten.interval,Ten.nearby⟩
@[expose] def long (p : Giga.Plan) : Rules := ⟨Giga.vertex p,Giga.interval,Giga.nearby⟩

namespace Rules
variable (r : Rules)

@[expose] def accept (u : Vertex) (d : Sample) : Option Vertex :=
  let v := observe d.stop
  if r.vertex v && r.interval d.poly u v then some v else none

/-- The final index is exclusive. A short proof can end inside a block
only if the next piece starts exactly where this one ends. -/
@[expose] def walk (b : ByteArray) (t : Tick) (j : Nat) :
    Nat → Nat → Vertex → Bool
  | 0, _, _ => false
  | n+1, offset, u =>
    match decode b offset with
    | none => false
    | some d =>
      match r.accept u d with
      | none => false
      | some v =>
        if n = 0 then
          decide (d.offset = b.size) &&
            (decide (d.stop = t) || decide (j%10000 = 0) && r.nearby v (observe t))
        else walk b t j n d.offset v

@[expose] def check (rev : Bool) (i n : Nat) (s t : Tick) (b : ByteArray) :=
  let u := observe s
  r.vertex u && r.vertex (observe t) && (decide (i ≠ 0) || Ten.origin rev u) &&
    r.walk b t (i+n) n 0 u

end Rules
end SJSUFeed
