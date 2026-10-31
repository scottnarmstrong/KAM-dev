/-
Copyright (c) 2026 Scott Armstrong, Zohar Komargodski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Zohar Komargodski
-/
module

public import KAM.LG00Cert.Final.Wit

/-!
# LG00-CERT final: refinedCore, part 2 (generated)
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate KAM.CertificateSharp KAM.CertificateSharp.V2 CertArith

theorem lg00RC2 :
    (lg00RW.num 2 lg00Cert.params lg00Cert.freqBox).okB (capQ (lg00RW.num 2 lg00Cert.params
      lg00Cert.freqBox) lg00Cert.params.μ lg00Cert.params.nuRay) (initQ lg00RW.R.bL lg00RW.R.bN
      lg00RW.R.bNt lg00RW.R.bT lg00Cert.params.σK lg00Cert.params.σB lg00Cert.params.σT
      lg00Cert.params.μ) lg00RW.core.Xs = true := by
  decide +kernel

end KAM.LG00Cert
