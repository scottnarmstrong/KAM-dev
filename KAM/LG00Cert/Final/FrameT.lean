/-
Copyright (c) 2026 Scott Armstrong, Zohar Komargodski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Zohar Komargodski
-/
module

public import KAM.LG00Cert.Final.Torsion
public import KAM.LG00Cert.Final.Wit

/-!
# LG00-CERT final: the frame bound of T (generated)
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate KAM.CertificateSharp KAM.CertificateSharp.V2 CertArith

theorem lg00_frameT : checkFrameT lg00Cert lg00RW.R.bT = true :=
  (checkFrameT_eq_of lg00GramCheck lg00TorsionModels).trans (by decide +kernel)

end KAM.LG00Cert
