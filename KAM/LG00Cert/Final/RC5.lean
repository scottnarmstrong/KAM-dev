/-
Copyright (c) 2026 Scott Armstrong, Zohar Komargodski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Zohar Komargodski
-/
module

public import KAM.LG00Cert.Final.Wit

/-!
# LG00-CERT final: refinedCore, part 5 (generated)
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate KAM.CertificateSharp KAM.CertificateSharp.V2 CertArith

theorem lg00RC5 :
    finalOkA (lg00RW.num 2 lg00Cert.params lg00Cert.freqBox) lg00Cert.params lg00Cert.freqBox
      lg00RW.core.Xs = true := by
  decide +kernel

end KAM.LG00Cert
