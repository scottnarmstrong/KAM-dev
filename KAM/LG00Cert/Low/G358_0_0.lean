/-
Copyright (c) 2026 Scott Armstrong, Zohar Komargodski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Zohar Komargodski
-/
module

public import KAM.LG00Cert.Low.Ckpt
public import KAM.LG00Cert.Kernel.ProductMemo

/-!
# LG00 cfgLow: product at slot 4485, part 0, shard group 0 (generated)
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00GLow_358_0_0 :
    groupOk lg00Cert.cfgLow [0, 4485]
      (lg00CkptLow.slotPair lg00Cert.weight 3677).1.poly
      (lg00CkptLow.slotPair lg00Cert.weight 4467).1.poly
      0 [0] = true := by
  decide +kernel

end KAM.LG00Cert
