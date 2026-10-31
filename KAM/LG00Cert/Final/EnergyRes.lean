/-
Copyright (c) 2026 Scott Armstrong, Zohar Komargodski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Zohar Komargodski
-/
module

public import KAM.LG00Cert.Data.Cert
public import KAM.LG00Cert.FormatQ
public import KAM.CertificateSharp.V2.RouteAll
public import KAM.LG00Cert.Full.Ckpt
public import KAM.LG00Cert.Jet

/-!
# LG00-CERT final: the energy (generated)
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate KAM.CertificateSharp KAM.CertificateSharp.V2 CertArith

theorem lg00_energyRes : energyOk 2 lg00Cert.weight lg00Cert.piEnc
    (lg00CkptFull.slotPair lg00Cert.weight lg00Jet.v0).1 lg00Cert.params.E0
    lg00Cert.params.err = true := by
  decide +kernel

end KAM.LG00Cert
