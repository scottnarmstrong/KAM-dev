/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Links.Cover

/-!
Derive the two-sided conclusions from proofs which expose only their
two exterior vertices. Each proof starts at block zero and covers the
same positive number of blocks.
-/

public section
noncomputable section
namespace SJSULinks
open SJSUReplay SJSUReplay.Method
open SJSUAnalysis SJSUAnalysis.PlanarModel SJSUAnalysis.PlanarBridge

variable {u v x y : Vertex} {n : Nat}
variable (h : Cover false 0 n u v) (g : Cover true 0 n x y) (hn : n ≤ 400)

include h g hn

theorem physical {z : Canonical.Phase 2}
    (hx : ‖Canonical.input l μ ν z-center‖ ≤ 1/10^21) :
    Result (2500*n) z := by
  obtain ⟨_,_,a⟩ := both h g
  exact a.physical_bound h.positive hn hx

theorem noCrossing {z : Canonical.Phase 2} (hx : SJSULP.Cube z (7/10^24)) :
    SJSULP.NoCrossing z (l*(2500*n)) := by
  obtain ⟨_,_,a⟩ := both h g
  exact a.noCrossing h.positive hn hx

theorem exactOrbit : Result (2500*n) (fromPhysical l ν c center) := by
  obtain ⟨_,_,a⟩ := both h g
  exact a.exactOrbit h.positive hn

omit hn h g in
theorem million (p : Cover false 0 400 u v) (q : Cover true 0 400 x y) :
    FullMillion (fromPhysical l ν c center) := by
  obtain ⟨_,_,a⟩ := both p q
  exact a.million

end SJSULinks
end
