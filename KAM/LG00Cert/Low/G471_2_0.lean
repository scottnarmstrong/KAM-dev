/-
Copyright (c) 2026 Scott Armstrong, Zohar Komargodski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Zohar Komargodski
-/
module

public import KAM.LG00Cert.Low.Ckpt
public import KAM.LG00Cert.Kernel.ProductMemo

/-!
# LG00 cfgLow: product at slot 6242, part 2, shard group 0 (generated)
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00GLow_471_2_0 :
    groupOk lg00Cert.cfgLow [0, 6242]
      (lg00CkptLow.slotPair lg00Cert.weight 5151).1.poly
      (lg00CkptLow.slotPair lg00Cert.weight 6215).1.poly
      2 [0] = true := by
  decide +kernel

end KAM.LG00Cert
