/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Replay.Wire

/-!
Parallel replay. Each block contains 10,001 vertices and 10,000 steps. The
raw bytes of a common vertex must agree on both sides. The tests on a block
are independent of the order in which the other blocks have been computed.
-/

public section
namespace SJSUReplay.Wire
open PlanarSummary

structure Block where
  vertices : Nat → ByteArray
  steps : Nat → ByteArray

abbrev Batch := Nat → Block

@[expose] def Block.node (b : Block) (i : Nat) := readVertex (b.vertices i)
@[expose] def Block.jet (b : Block) (i : Nat) := readJet (b.steps i)

@[expose] def Block.check (b : Block) (r : Row) :=
  (List.range 10000).all fun i => accept r (b.node i) (b.jet i) (b.node (i+1))

@[expose] def connected (a : Batch) (k : Nat) :=
  decide (k = 0 ∨ (a (k-1)).vertices 10000 = (a k).vertices 0)

@[expose] def checks (a : Batch) : Nat → List Row → Bool
  | k, [] => decide (10000*k = 4000000)
  | k, r::rs => connected a k && (a k).check r && checks a (k+1) rs

@[expose] def joined (a : Batch) : Series where
  node i := if i = 0 then (a 0).node 0
            else (a ((i-1)/10000)).node ((i-1)%10000+1)
  jet i := (a (i/10000)).jet (i%10000)

@[expose] def batchCheck (a : Batch) (rows : List Row) (s : Summary) (z : Point) :=
  starts ((a 0).node 0) z s && checks a 0 rows

@[expose] def bothDirections (a b : Batch) :=
  batchCheck a forwardRows forwardSummary (initial false) &&
    batchCheck b backwardRows backwardSummary (initial true)

end SJSUReplay.Wire
