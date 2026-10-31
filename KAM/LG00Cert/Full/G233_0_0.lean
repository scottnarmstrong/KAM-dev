/-
Copyright (c) 2026 Scott Armstrong, Zohar Komargodski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Zohar Komargodski
-/
module

public import KAM.LG00Cert.Full.Ckpt
public import KAM.LG00Cert.Kernel.ProductMemo

/-!
# LG00 cfgFull: product at slot 5089, part 0, shard group 0 (generated)
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00GFull_233_0_0 :
    groupOk lg00Cert.cfgFull [0, 5089]
      (lg00CkptFull.slotPair lg00Cert.weight 4559).1.poly
      (lg00CkptFull.slotPair lg00Cert.weight 5074).1.poly
      0 [0] = true := by
  decide +kernel

end KAM.LG00Cert
