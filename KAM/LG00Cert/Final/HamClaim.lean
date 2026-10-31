/-
Copyright (c) 2026 Scott Armstrong, Zohar Komargodski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Zohar Komargodski
-/
module

public import KAM.LG00Cert.Final.HC_d1sum
public import KAM.LG00Cert.Final.HC_d2rows
public import KAM.LG00Cert.Final.HC_d3row0
public import KAM.LG00Cert.Final.HC_d3row1
public import KAM.LG00Cert.Final.HC_d3row2
public import KAM.LG00Cert.Final.HC_d3row3
public import KAM.LG00Cert.Final.HC_d2sum
public import KAM.LG00Cert.Pilot.JetBridge
public import KAM.LG00Cert.Kernel.Bridges

/-!
# LG00-CERT final: checkHamClaim (generated)
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate KAM.CertificateSharp KAM.CertificateSharp.V2 CertArith

/-- **`checkHamClaim`** of the certificate at the witness's claim, through the jet bridge, the
chunked disc pass and the claimed sums in parts. -/
theorem lg00_hamClaim : checkHamClaim lg00Cert lg00RW.R = true :=
  checkHamClaim_of_jet lg00Ham_jet (by
    rw [lg00SlpBalls]
    exact hamClaimOk_of_parts lg00HC_d1sum lg00HC_d2rows (fun a ha => by
      rcases (show a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 by omega) with rfl | rfl | rfl | rfl
      exacts [lg00HC_d3row0, lg00HC_d3row1, lg00HC_d3row2, lg00HC_d3row3]) lg00HC_d2sum)

end KAM.LG00Cert
