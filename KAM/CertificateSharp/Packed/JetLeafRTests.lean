/-
Copyright (c) 2026 Scott Armstrong, Zohar Komargodski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Zohar Komargodski
-/
module

public import KAM.CertificateSharp.Packed.JetLeafR
public import KAM.CertificateSharp.Packed.JetTests

/-!
# Kernel tests of the rounding leaf (default build, cheap)

The landed arithmetic `CertFixed 128` and the toy book of `JetTests.lean` at the scale `2^64`. The
constant `1/3` is read at `2^128` and floor-divided to `⌊2^64 / 3⌋`; its remainder goes into the
radius, which becomes positive. With the book at `2^128` nothing is rounded. A book above `2^128`
is refused.
-/

@[expose] public noncomputable section

namespace KAM.CertificateSharp.Packed.JetLeafRTests

open KAM KAM.Certificate KAM.CertificateSharp.Packed KAM.CertificateSharp.Packed.JetTests

/-- The landed arithmetic. -/
abbrev G := CertFixed 128

def gPe : PiEnclosure G := ⟨⟨0⟩, ⟨0⟩, 1, 1⟩

def gCfg : ModelConfig G := ⟨24, 30, 12, CertFixed.toMant 128, []⟩

/-- The toy book at the scale `2^128`, and one above it. -/
def tJb128 : JBook := { tJb with P := 128 }

def tJb200 : JBook := { tJb with P := 200 }

/-- `1/3` at `2^64`: the mantissa `⌊2^64 / 3⌋` on the one-slot layout. -/
example : ((jLeafR tW gPe gCfg tJb true (2 ^ 66) (constModel 2 (1 / 3 : ℚ) 0 0 : CertModel G)).map
    fun nd => (nd.x.re, nd.x.im, nd.e)) = some (6148914691236517205, 0, 64) := by
  decide +kernel

/-- The remainder is in the radius. -/
example : ((jLeafR tW gPe gCfg tJb true (2 ^ 66) (constModel 2 (1 / 3 : ℚ) 0 0 : CertModel G)).map
    fun nd => decide (0 < nd.r.m)) = some true := by
  decide +kernel

/-- At `2^128` the rounding leaf is the leaf: the same mantissas and the same radius. -/
example : ((jLeafR tW gPe gCfg tJb128 true (2 ^ 130) (constModel 2 (1 / 3 : ℚ) 0 0 :
    CertModel G)).map fun nd => (nd.x.re, nd.x.im, nd.r.m)) =
    ((jLeaf tW gPe gCfg tJb128 true (2 ^ 130) (constModel 2 (1 / 3 : ℚ) 0 0 :
    CertModel G)).map fun nd => (nd.x.re, nd.x.im, nd.r.m)) := by
  decide +kernel

/-- A book above the landed precision is refused. -/
example : (jLeafR tW gPe gCfg tJb200 true (2 ^ 210) (constModel 2 (1 / 3 : ℚ) 0 0 :
    CertModel G)).isNone = true := by
  decide +kernel

end KAM.CertificateSharp.Packed.JetLeafRTests
