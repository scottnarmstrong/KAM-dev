/-
Copyright (c) 2026 Scott Armstrong, Zohar Komargodski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Zohar Komargodski
-/
module

public import KAM.LG00Cert.Data.Cert
public import KAM.LG00Cert.FormatK
public import KAM.LG00Cert.FormatQ
public import KAM.LG00Cert.Kernel.DecodeChunks
public import KAM.LG00Cert.Kernel.Ranges
public import KAM.LG00Cert.Full.Ckpt
public import KAM.LG00Cert.Kernel.PlanSplit
public import KAM.LG00Cert.Kernel.SegFast
public import KAM.LG00Cert.Kernel.WitMemo
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Full stage, module 1032 (generated)

Pieces: Gp649_0_0 (group), Gp649_0_1 (group).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00FullPg_p649_0_0 :
    groupOk lg00Cert.cfgFull [0, 7161]
      ((lg00CkptFull.slotPair lg00Cert.weight 6353).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 7143).1.poly)
      0 [0] = true := by
  decide +kernel

theorem lg00FullPg_p649_0_1 :
    groupOk lg00Cert.cfgFull [0, 7161]
      ((lg00CkptFull.slotPair lg00Cert.weight 6353).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 7143).1.poly)
      0 [1] = true := by
  decide +kernel

end KAM.LG00Cert
