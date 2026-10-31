/-
Copyright (c) 2026 Scott Armstrong, Zohar Komargodski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Zohar Komargodski
-/
module

public import KAM.LG00Cert.Final.Static
public import KAM.LG00Cert.Final.Embedding
public import KAM.LG00Cert.Final.Invariance
public import KAM.LG00Cert.Final.Torsion
public import KAM.LG00Cert.Final.HamClaim
public import KAM.LG00Cert.Final.Frames
public import KAM.LG00Cert.Final.RefinedCore
public import KAM.LG00Cert.Balls.HamBounds

/-!
# LG00-CERT final: the v2 check (generated)
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate KAM.CertificateSharp KAM.CertificateSharp.V2 CertArith

/-- **The v2 certifier passes on `lg00Cert`** at route A refined with the witness `lg00RW`. -/
theorem lg00_check :
    checkTorusCertificateV2 routeV2All lg00Cert
      (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr lg00RW))))) = true := by
  rw [checkTorusCertificateV2_routeV2All_aRefined]
  show ((checkStatic lg00Cert && checkHamBounds lg00Cert && checkEmbedding lg00Cert &&
    checkInvariance lg00Cert && checkEnergy lg00Cert && checkGram lg00Cert && checkTorsion
      lg00Cert) &&
    (checkHamClaim lg00Cert lg00RW.R && checkFrameMajorants lg00Cert (lg00RW.R.frame
      lg00Cert.freqBox) &&
      refinedCore 2 lg00Cert.params lg00Cert.freqBox lg00RW)) = true
  rw [lg00_checkStatic, lg00_hamBounds, lg00_checkEmbedding, lg00_checkInvariance, lg00_checkEnergy,
    lg00_checkGram, lg00_checkTorsion, lg00_hamClaim, lg00_frames, lg00_refinedCore]
  rfl

end KAM.LG00Cert
