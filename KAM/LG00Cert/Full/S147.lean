/-
Copyright (c) 2026 Scott Armstrong, Zohar Komargodski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Zohar Komargodski
-/
module

public import KAM.LG00Cert.Full.Ckpt

/-!
# LG00 cfgFull segment 147: ops [2673, 2694) (generated)
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00SegFull_147 :
    lg00CkptFull.segOk
      2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00Cert.cfgFull lg00Cert.piEnc
      147 = true := by
  decide +kernel

end KAM.LG00Cert
