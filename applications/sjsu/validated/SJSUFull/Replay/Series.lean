/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Replay.Node
public import SJSUFull.Replay.Test

/-! Composition with the 400 literal block summaries in each direction. -/

public section
namespace SJSUReplay
open PlanarSummary

structure Series where
  node : Nat → Vertex
  jet : Nat → Jet

/-- The left frame controls transport across the step.
The right inverse pays for the error at the join. -/
@[expose] def accept (r : Row) (u : Vertex) (d : Jet) (v : Vertex) : Bool :=
  decide (u.b ≤ (r.frame+1)*2^48) && decide (v.p ≤ r.inverse) &&
  vertex v && interval d u v

@[expose] def blocks (a : Series) : Nat → List Row → Bool
  | k, [] => decide (k = 4000000)
  | k, r::rs =>
    (List.range 10000).all (fun i => accept r (a.node (k+i)) (a.jet (k+i)) (a.node (k+i+1))) &&
    blocks a (k+10000) rs

@[expose] def verify (a : Series) (rows : List Row) (s : Summary) (z : Point) :=
  starts (a.node 0) z s && blocks a 0 rows

@[expose] def passes (a b : Series) :=
  verify a forwardRows forwardSummary (initial false) &&
  verify b backwardRows backwardSummary (initial true)

end SJSUReplay
