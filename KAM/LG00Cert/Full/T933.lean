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
public import KAM.LG00Cert.Full.D22
public import KAM.LG00Cert.Full.D23
public import KAM.LG00Cert.Kernel.PlanSplit
public import KAM.LG00Cert.Kernel.SegFast
public import KAM.LG00Cert.Kernel.WitMemo
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Full stage, module 933 (generated)

Pieces: Gp583_0_2 (group), Cp583_0_0 (chunk), Cp583_0_1 (chunk), Cp583_0_2 (chunk).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00FullPg_p583_0_2 :
    groupOk lg00Cert.cfgFull [0, 6232]
      ((lg00CkptFull.slotPair lg00Cert.weight 5152).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 6213).1.poly)
      0 [2] = true := by
  decide +kernel

theorem lg00FullCk_p583_0_0 :
    chunkOk lg00Cert.cfgFull lg00Cert.weight [0, 6232] 0 107 0 lg00FullCh_p583_0_0 = true := by
  decide +kernel

theorem lg00FullCk_p583_0_1 :
    chunkOk lg00Cert.cfgFull lg00Cert.weight [0, 6232] 0 107 1500 lg00FullCh_p583_0_1 = true := by
  decide +kernel

theorem lg00FullCk_p583_0_2 :
    chunkOk lg00Cert.cfgFull lg00Cert.weight [0, 6232] 0 107 3000 lg00FullCh_p583_0_2 = true := by
  decide +kernel

end KAM.LG00Cert
