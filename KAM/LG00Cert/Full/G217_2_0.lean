/-
Copyright (c) 2026 Scott Armstrong, Zohar Komargodski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Zohar Komargodski
-/
module

public import KAM.LG00Cert.Full.Ckpt
public import KAM.LG00Cert.Kernel.ProductMemo

/-!
# LG00 cfgFull: product at slot 4484, part 2, shard group 0 (generated)
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00GFull_217_2_0 :
    groupOk lg00Cert.cfgFull [0, 4484]
      (lg00CkptFull.slotPair lg00Cert.weight 3674).1.poly
      (lg00CkptFull.slotPair lg00Cert.weight 4469).1.poly
      2 [0] = true := by
  decide +kernel

end KAM.LG00Cert
