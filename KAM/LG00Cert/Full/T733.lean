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
public import KAM.LG00Cert.Full.D19
public import KAM.LG00Cert.Kernel.PlanSplit
public import KAM.LG00Cert.Kernel.SegFast
public import KAM.LG00Cert.Kernel.WitMemo
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Full stage, module 733 (generated)

Pieces: Gp456_0_2 (group), Cp456_0_0 (chunk), Cp456_0_1 (chunk), Cp456_0_2 (chunk).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00FullPg_p456_0_2 :
    groupOk lg00Cert.cfgFull [0, 4485]
      ((lg00CkptFull.slotPair lg00Cert.weight 3677).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 4467).1.poly)
      0 [2] = true := by
  decide +kernel

theorem lg00FullCk_p456_0_0 :
    chunkOk lg00Cert.cfgFull lg00Cert.weight [0, 4485] 0 108 0 lg00FullCh_p456_0_0 = true := by
  decide +kernel

theorem lg00FullCk_p456_0_1 :
    chunkOk lg00Cert.cfgFull lg00Cert.weight [0, 4485] 0 108 1500 lg00FullCh_p456_0_1 = true := by
  decide +kernel

theorem lg00FullCk_p456_0_2 :
    chunkOk lg00Cert.cfgFull lg00Cert.weight [0, 4485] 0 108 3000 lg00FullCh_p456_0_2 = true := by
  decide +kernel

end KAM.LG00Cert
