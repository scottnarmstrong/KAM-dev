/-
Copyright (c) 2026 Scott Armstrong, Zohar Komargodski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Zohar Komargodski
-/
module

public import KAM.CertificateSharp.V2.Tests.RouteBToy
public import KAM.CertificateSharp.V2.RouteAll

/-!
# Route-B frame regression tests

Removing the unused torsion sup claim preserves the complete certificate check.
Required frame bounds and the base torsion inverse remain checked. Route A
retains its torsion sup check. These small kernel tests use the existing toy;
they do not replay a lunar certificate.
-/

@[expose] public section

namespace KAM.CertificateSharp.V2

open KAM.Certificate

/-- Route B accepts even with a zero unused torsion majorant. -/
theorem toyB_zero_torsion_sup_passes :
    checkTorusCertificateV2 routeBRefined toyB
      { toyRefinedBWit with R := { toyRefinedBWit.R with bT := 0 } } = true := by
  decide +kernel

/-- The repaired test still yields the same torus conclusion. -/
theorem toyB_zero_torsion_sup_torus : CertifiedTorus toyB ![lunarNuMinus / 2, 1 / 2] :=
  checkTorusCertificateV2_sound routeBRefined toyB_zero_torsion_sup_passes toyB_freq toyB_dio

/-- An understated tangent bound is rejected. -/
theorem toyB_zero_tangent_rejects :
    checkTorusCertificateV2 routeBRefined toyB
      { toyRefinedBWit with R := { toyRefinedBWit.R with bL := 0 } } = false := by
  decide +kernel

/-- An understated normal bound is rejected. -/
theorem toyB_zero_normal_rejects :
    checkTorusCertificateV2 routeBRefined toyB
      { toyRefinedBWit with R := { toyRefinedBWit.R with bN := 0 } } = false := by
  decide +kernel

/-- An understated transposed normal bound is rejected. -/
theorem toyB_zero_normal_transpose_rejects :
    checkTorusCertificateV2 routeBRefined toyB
      { toyRefinedBWit with R := { toyRefinedBWit.R with bNt := 0 } } = false := by
  decide +kernel

/-- The necessary base torsion inverse is still checked. -/
theorem toyB_missing_torsion_inverse_rejects :
    checkTorusCertificateV2 routeBRefined { toyB with torsInv := [] } toyRefinedBWit = false := by
  decide +kernel

/-- Route A continues to reject the same zero torsion sup claim. -/
theorem toyA_zero_torsion_sup_rejects :
    checkTorusCertificateV2 routeARefined toyCert2
      { toyRefinedWit with R := { toyRefinedWit.R with bT := 0 } } = false := by
  decide +kernel

/-- The named constructor selects refined B inside the combined engine. -/
theorem toyB_named_route_passes :
    checkTorusCertificateV2 routeV2All toyB (AllWitness.bRefined toyRefinedBWit) = true := by
  change checkTorusCertificateV2 routeV2All toyB
    (Sum.inr (Sum.inr (Sum.inr toyRefinedBWit))) = true
  rw [checkTorusCertificateV2_routeV2All_bRefined]
  exact toyB_refinedB_passes

end KAM.CertificateSharp.V2

end
