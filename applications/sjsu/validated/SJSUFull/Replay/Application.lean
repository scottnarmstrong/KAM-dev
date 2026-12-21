/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Replay.BatchProof
public import SJSUFull.Bridge.FullSJSU

/-!
Interface to the unaveraged, planar four-body theorem. The hypotheses here
are equalities of ordinary Booleans. Running the program alone does not
supply proofs of those equalities.
-/

public section
noncomputable section
namespace SJSUReplay.Wire
open SJSUAnalysis SJSUAnalysis.PlanarModel SJSUAnalysis.PlanarBridge

theorem millionExact {a b : Batch} (h : bothDirections a b = true) :
    FullMillion (fromPhysical l ν c center) :=
  fullMillionExact (soundBlocks h)

theorem millionPhysical {a b : Batch} (h : bothDirections a b = true)
    {z : Canonical.Phase 2} (hx : ‖Canonical.input l μ ν z-center‖ ≤ 1/10^21) :
    FullMillion z :=
  fullMillion (soundBlocks h) hx

theorem millionBox {a b : Batch} (h : bothDirections a b = true)
    {z : Canonical.Phase 2} (hx : ‖z-anchor‖ ≤ 7/10^24) :
    FullMillion z :=
  fullMillionBox (soundBlocks h) hx

end SJSUReplay.Wire
end
