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
# LG00-CERT final: invariance row 0 (generated)
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate KAM.CertificateSharp KAM.CertificateSharp.V2 CertArith

theorem lg00_invRow0 : ble ((invarianceModel 2 lg00Cert.emb lg00Cert.freqBox lg00Cert.params.s
    lg00Cert.weight lg00Cert.cfgFull lg00Cert.piEnc ((d1Slots 2 lg00Jet).map fun i =>
      (lg00CkptFull.slotPair lg00Cert.weight i).1) 0).supBound
      lg00Cert.weight) (ofRatDown lg00Cert.params.err) = true := by
  decide +kernel

end KAM.LG00Cert
