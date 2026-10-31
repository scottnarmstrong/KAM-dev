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
public import KAM.LG00Cert.Full.D8
public import KAM.LG00Cert.Kernel.PlanSplit
public import KAM.LG00Cert.Kernel.SegFast
public import KAM.LG00Cert.Kernel.WitMemo
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Full stage, module 177 (generated)

Pieces: Gp187_0_0 (group), Rp187_0 (part), Cvp187_1 (decide), Gp187_1_0 (group), Rp187_1 (part),
  Cvp187_2 (decide), Gp187_2_0 (group), Cp187_2_0 (chunk), Cp187_2_1 (chunk), Cp187_2_2 (chunk),
  Cp187_2_3 (chunk), Cp187_2_4 (chunk), Cp187_2_5 (chunk), Cp187_2_6 (chunk).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00FullPg_p187_0_0 :
    groupOk lg00Cert.cfgFull [0, 1502]
      ((lg00CkptFull.slotPair lg00Cert.weight 849).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 1487).1.poly)
      0 [0] = true := by
  decide +kernel

theorem lg00FullPrt_p187_0 :
    realPart lg00Cert.weight lg00Cert.cfgFull [0, 1502]
      ((lg00CkptFull.slotPair lg00Cert.weight 849).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 1487).1.poly)
      0 = some ([], 0) := by
  decide +kernel

theorem lg00FullCv_p187_1 :
    coverOk lg00Cert.cfgFull [0, 1502] 1 [[0]] = true := by
  decide +kernel

theorem lg00FullPg_p187_1_0 :
    groupOk lg00Cert.cfgFull [0, 1502]
      ((lg00CkptFull.slotPair lg00Cert.weight 849).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 1487).1.poly)
      1 [0] = true := by
  decide +kernel

theorem lg00FullPrt_p187_1 :
    realPart lg00Cert.weight lg00Cert.cfgFull [0, 1502]
      ((lg00CkptFull.slotPair lg00Cert.weight 849).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 1487).1.poly)
      1 = some ([], 0) := by
  decide +kernel

theorem lg00FullCv_p187_2 :
    coverOk lg00Cert.cfgFull [0, 1502] 2 [[0, 1, 2]] = true := by
  decide +kernel

theorem lg00FullPg_p187_2_0 :
    groupOk lg00Cert.cfgFull [0, 1502]
      ((lg00CkptFull.slotPair lg00Cert.weight 849).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 1487).1.poly)
      2 [0, 1, 2] = true := by
  decide +kernel

theorem lg00FullCk_p187_2_0 :
    chunkOk lg00Cert.cfgFull lg00Cert.weight [0, 1502] 2 115 0 lg00FullCh_p187_2_0 = true := by
  decide +kernel

theorem lg00FullCk_p187_2_1 :
    chunkOk lg00Cert.cfgFull lg00Cert.weight [0, 1502] 2 115 1500 lg00FullCh_p187_2_1 = true := by
  decide +kernel

theorem lg00FullCk_p187_2_2 :
    chunkOk lg00Cert.cfgFull lg00Cert.weight [0, 1502] 2 115 3000 lg00FullCh_p187_2_2 = true := by
  decide +kernel

theorem lg00FullCk_p187_2_3 :
    chunkOk lg00Cert.cfgFull lg00Cert.weight [0, 1502] 2 115 4500 lg00FullCh_p187_2_3 = true := by
  decide +kernel

theorem lg00FullCk_p187_2_4 :
    chunkOk lg00Cert.cfgFull lg00Cert.weight [0, 1502] 2 115 6000 lg00FullCh_p187_2_4 = true := by
  decide +kernel

theorem lg00FullCk_p187_2_5 :
    chunkOk lg00Cert.cfgFull lg00Cert.weight [0, 1502] 2 115 7500 lg00FullCh_p187_2_5 = true := by
  decide +kernel

theorem lg00FullCk_p187_2_6 :
    chunkOk lg00Cert.cfgFull lg00Cert.weight [0, 1502] 2 115 9000 lg00FullCh_p187_2_6 = true := by
  decide +kernel

end KAM.LG00Cert
