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
public import KAM.LG00Cert.Full.D13
public import KAM.LG00Cert.Full.T471
public import KAM.LG00Cert.Full.T472
public import KAM.LG00Cert.Kernel.PlanSplit
public import KAM.LG00Cert.Kernel.SegFast
public import KAM.LG00Cert.Kernel.WitMemo
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Full stage, module 473 (generated)

Pieces: Cp309_0_7 (chunk), Hp309_0 (head), Rp309_0 (part), Cvp309_1 (decide), Gp309_1_0 (group),
  Rp309_1 (part), Cvp309_2 (decide), Gp309_2_0 (group), Rp309_2 (part), Cvp309_3 (decide).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00FullCk_p309_0_7 :
    chunkOk lg00Cert.cfgFull lg00Cert.weight [0, 2708] 0 106 10500 lg00FullCh_p309_0_7 = true := by
  decide +kernel

theorem lg00FullHd_p309_0 :
    partHeadOk lg00Cert.cfgFull [0, 2708]
      ((lg00CkptFull.slotPair lg00Cert.weight 2585).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 2704).1.poly)
      0 128 106 0 (chunksLen [lg00FullCh_p309_0_0, lg00FullCh_p309_0_1, lg00FullCh_p309_0_2,
        lg00FullCh_p309_0_3, lg00FullCh_p309_0_4, lg00FullCh_p309_0_5, lg00FullCh_p309_0_6,
        lg00FullCh_p309_0_7]) = true := by
  decide +kernel

theorem lg00FullPrt_p309_0 :
    realPart lg00Cert.weight lg00Cert.cfgFull [0, 2708]
      ((lg00CkptFull.slotPair lg00Cert.weight 2585).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 2704).1.poly)
      0 = some (chunksPart lg00Cert.weight 128 106 [lg00FullCh_p309_0_0, lg00FullCh_p309_0_1,
        lg00FullCh_p309_0_2, lg00FullCh_p309_0_3, lg00FullCh_p309_0_4, lg00FullCh_p309_0_5,
        lg00FullCh_p309_0_6, lg00FullCh_p309_0_7]) :=
  realPart_of_chunks lg00FullHd_p309_0 (ChunksOk.cons lg00FullCk_p309_0_0 (ChunksOk.cons
    lg00FullCk_p309_0_1 (ChunksOk.cons lg00FullCk_p309_0_2 (ChunksOk.cons lg00FullCk_p309_0_3
    (ChunksOk.cons lg00FullCk_p309_0_4 (ChunksOk.cons lg00FullCk_p309_0_5 (ChunksOk.cons
    lg00FullCk_p309_0_6 (ChunksOk.cons lg00FullCk_p309_0_7 ChunksOk.nil))))))))

theorem lg00FullCv_p309_1 :
    coverOk lg00Cert.cfgFull [0, 2708] 1 [[0]] = true := by
  decide +kernel

theorem lg00FullPg_p309_1_0 :
    groupOk lg00Cert.cfgFull [0, 2708]
      ((lg00CkptFull.slotPair lg00Cert.weight 2585).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 2704).1.poly)
      1 [0] = true := by
  decide +kernel

theorem lg00FullPrt_p309_1 :
    realPart lg00Cert.weight lg00Cert.cfgFull [0, 2708]
      ((lg00CkptFull.slotPair lg00Cert.weight 2585).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 2704).1.poly)
      1 = some ([], 0) := by
  decide +kernel

theorem lg00FullCv_p309_2 :
    coverOk lg00Cert.cfgFull [0, 2708] 2 [[0]] = true := by
  decide +kernel

theorem lg00FullPg_p309_2_0 :
    groupOk lg00Cert.cfgFull [0, 2708]
      ((lg00CkptFull.slotPair lg00Cert.weight 2585).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 2704).1.poly)
      2 [0] = true := by
  decide +kernel

theorem lg00FullPrt_p309_2 :
    realPart lg00Cert.weight lg00Cert.cfgFull [0, 2708]
      ((lg00CkptFull.slotPair lg00Cert.weight 2585).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 2704).1.poly)
      2 = some ([], 0) := by
  decide +kernel

theorem lg00FullCv_p309_3 :
    coverOk lg00Cert.cfgFull [0, 2708] 3 [[0]] = true := by
  decide +kernel

end KAM.LG00Cert
