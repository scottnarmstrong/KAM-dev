/-
Copyright (c) 2026 Scott Armstrong, Zohar Komargodski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Zohar Komargodski
-/
module

public import KAM.LG00Cert.Final.Wit

/-!
# LG00-CERT final: refinedCore, part 4 (generated)
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate KAM.CertificateSharp KAM.CertificateSharp.V2 CertArith

theorem lg00RC4 :
    classicalOk 2 lg00Cert.params.tau lg00RW.core.J ((lg00RW.num 2 lg00Cert.params
      lg00Cert.freqBox).δ lg00RW.core.kp) (lg00RW.num 2 lg00Cert.params lg00Cert.freqBox).ctail =
      true := by
  decide +kernel

end KAM.LG00Cert
