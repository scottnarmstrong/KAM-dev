/-
Copyright (c) 2026 Scott Armstrong, Zohar Komargodski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Zohar Komargodski
-/
module

public import KAM.LG00Cert.Final.FrameL
public import KAM.LG00Cert.Final.FrameN
public import KAM.LG00Cert.Final.FrameT

/-!
# LG00-CERT final: the frame majorants (generated)
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate KAM.CertificateSharp KAM.CertificateSharp.V2 CertArith

theorem lg00_frameOm : checkFrameOmega lg00Cert (freqNormUp lg00Cert.freqBox) = true := by
  decide +kernel

theorem lg00_frames : checkFrameMajorants lg00Cert (lg00RW.R.frame lg00Cert.freqBox) = true := by
  show (checkFrameL lg00Cert lg00RW.R.bL && checkFrameN lg00Cert lg00RW.R.bN lg00RW.R.bNt &&
    checkFrameT lg00Cert lg00RW.R.bT && checkFrameOmega lg00Cert (freqNormUp lg00Cert.freqBox)) =
      true
  rw [lg00_frameL, lg00_frameN, lg00_frameT, lg00_frameOm]
  rfl

end KAM.LG00Cert
