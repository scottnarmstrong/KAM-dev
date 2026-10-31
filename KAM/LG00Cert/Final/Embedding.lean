/-
Copyright (c) 2026 Scott Armstrong, Zohar Komargodski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Zohar Komargodski
-/
module

public import KAM.LG00Cert.Data.Cert
public import KAM.LG00Cert.FormatQ
public import KAM.CertificateSharp.V2.RouteAll

/-!
# LG00-CERT final: checkEmbedding (generated)
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate KAM.CertificateSharp KAM.CertificateSharp.V2 CertArith

theorem lg00_checkEmbedding : checkEmbedding lg00Cert = true := by
  decide +kernel

end KAM.LG00Cert
