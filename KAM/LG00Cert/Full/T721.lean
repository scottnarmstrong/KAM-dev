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
public import KAM.LG00Cert.Full.D18
public import KAM.LG00Cert.Kernel.PlanSplit
public import KAM.LG00Cert.Kernel.SegFast
public import KAM.LG00Cert.Kernel.WitMemo
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Full stage, module 721 (generated)

Pieces: Gp454_2_1 (group), Gp454_2_2 (group), Cp454_2_0 (chunk), Cp454_2_1 (chunk).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00FullPg_p454_2_1 :
    groupOk lg00Cert.cfgFull [0, 4483]
      ((lg00CkptFull.slotPair lg00Cert.weight 3674).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 4468).1.poly)
      2 [1] = true := by
  decide +kernel

theorem lg00FullPg_p454_2_2 :
    groupOk lg00Cert.cfgFull [0, 4483]
      ((lg00CkptFull.slotPair lg00Cert.weight 3674).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 4468).1.poly)
      2 [2] = true := by
  decide +kernel

theorem lg00FullCk_p454_2_0 :
    chunkOk lg00Cert.cfgFull lg00Cert.weight [0, 4483] 2 121 0 lg00FullCh_p454_2_0 = true := by
  decide +kernel

theorem lg00FullCk_p454_2_1 :
    chunkOk lg00Cert.cfgFull lg00Cert.weight [0, 4483] 2 121 1500 lg00FullCh_p454_2_1 = true := by
  decide +kernel

end KAM.LG00Cert
