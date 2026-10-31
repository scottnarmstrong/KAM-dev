/-
Copyright (c) 2026 Scott Armstrong, Zohar Komargodski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Zohar Komargodski
-/
module

public import KAM.LG00Cert.Full.Ckpt

/-!
# LG00-CERT pilot: InvRow1
-/

@[expose] public section

namespace KAM.LG00Cert

open KAM KAM.Certificate CertArith

theorem lg00_invRow1 : ble ((invarianceModel 2 lg00Cert.emb lg00Cert.freqBox lg00Cert.params.s
    lg00Cert.weight lg00Cert.cfgFull lg00Cert.piEnc ((d1Slots 2 lg00Jet).map fun i =>
      (lg00CkptFull.slotPair lg00Cert.weight i).1) 1).supBound lg00Cert.weight)
    (CertArith.ofRatDown lg00Cert.params.err) = true := by decide +kernel

end KAM.LG00Cert
