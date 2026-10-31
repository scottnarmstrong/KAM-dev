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
public import KAM.LG00Cert.Kernel.PlanSplit
public import KAM.LG00Cert.Kernel.SegFast
public import KAM.LG00Cert.Kernel.WitMemo
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Full stage, module 921 (generated)

Pieces: Gp581_2_1 (group), Gp581_2_2 (group), Cp581_2_0 (chunk), Cp581_2_1 (chunk).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00FullPg_p581_2_1 :
    groupOk lg00Cert.cfgFull [0, 6230]
      ((lg00CkptFull.slotPair lg00Cert.weight 5150).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 6215).1.poly)
      2 [1] = true := by
  decide +kernel

theorem lg00FullPg_p581_2_2 :
    groupOk lg00Cert.cfgFull [0, 6230]
      ((lg00CkptFull.slotPair lg00Cert.weight 5150).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 6215).1.poly)
      2 [2] = true := by
  decide +kernel

theorem lg00FullCk_p581_2_0 :
    chunkOk lg00Cert.cfgFull lg00Cert.weight [0, 6230] 2 118 0 lg00FullCh_p581_2_0 = true := by
  decide +kernel

theorem lg00FullCk_p581_2_1 :
    chunkOk lg00Cert.cfgFull lg00Cert.weight [0, 6230] 2 118 1500 lg00FullCh_p581_2_1 = true := by
  decide +kernel

end KAM.LG00Cert
