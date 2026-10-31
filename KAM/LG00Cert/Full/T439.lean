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
public import KAM.LG00Cert.Full.T437
public import KAM.LG00Cert.Full.T438
public import KAM.LG00Cert.Kernel.PlanSplit
public import KAM.LG00Cert.Kernel.SegFast
public import KAM.LG00Cert.Kernel.WitMemo
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Full stage, module 439 (generated)

Pieces: Cp289_0_6 (chunk), Hp289_0 (head), Rp289_0 (part), Cvp289_1 (decide), Gp289_1_0 (group),
  Rp289_1 (part), Cvp289_2 (decide), Gp289_2_0 (group), Rp289_2 (part), Cvp289_3 (decide).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00FullCk_p289_0_6 :
    chunkOk lg00Cert.cfgFull lg00Cert.weight [0, 2585] 0 100 9000 lg00FullCh_p289_0_6 = true := by
  decide +kernel

theorem lg00FullHd_p289_0 :
    partHeadOk lg00Cert.cfgFull [0, 2585]
      ((lg00CkptFull.slotPair lg00Cert.weight 2578).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 2574).1.poly)
      0 128 100 0 (chunksLen [lg00FullCh_p289_0_0, lg00FullCh_p289_0_1, lg00FullCh_p289_0_2,
        lg00FullCh_p289_0_3, lg00FullCh_p289_0_4, lg00FullCh_p289_0_5, lg00FullCh_p289_0_6]) = true
    := by
  decide +kernel

theorem lg00FullPrt_p289_0 :
    realPart lg00Cert.weight lg00Cert.cfgFull [0, 2585]
      ((lg00CkptFull.slotPair lg00Cert.weight 2578).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 2574).1.poly)
      0 = some (chunksPart lg00Cert.weight 128 100 [lg00FullCh_p289_0_0, lg00FullCh_p289_0_1,
        lg00FullCh_p289_0_2, lg00FullCh_p289_0_3, lg00FullCh_p289_0_4, lg00FullCh_p289_0_5,
        lg00FullCh_p289_0_6]) :=
  realPart_of_chunks lg00FullHd_p289_0 (ChunksOk.cons lg00FullCk_p289_0_0 (ChunksOk.cons
    lg00FullCk_p289_0_1 (ChunksOk.cons lg00FullCk_p289_0_2 (ChunksOk.cons lg00FullCk_p289_0_3
    (ChunksOk.cons lg00FullCk_p289_0_4 (ChunksOk.cons lg00FullCk_p289_0_5 (ChunksOk.cons
    lg00FullCk_p289_0_6 ChunksOk.nil)))))))

theorem lg00FullCv_p289_1 :
    coverOk lg00Cert.cfgFull [0, 2585] 1 [[0]] = true := by
  decide +kernel

theorem lg00FullPg_p289_1_0 :
    groupOk lg00Cert.cfgFull [0, 2585]
      ((lg00CkptFull.slotPair lg00Cert.weight 2578).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 2574).1.poly)
      1 [0] = true := by
  decide +kernel

theorem lg00FullPrt_p289_1 :
    realPart lg00Cert.weight lg00Cert.cfgFull [0, 2585]
      ((lg00CkptFull.slotPair lg00Cert.weight 2578).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 2574).1.poly)
      1 = some ([], 0) := by
  decide +kernel

theorem lg00FullCv_p289_2 :
    coverOk lg00Cert.cfgFull [0, 2585] 2 [[0]] = true := by
  decide +kernel

theorem lg00FullPg_p289_2_0 :
    groupOk lg00Cert.cfgFull [0, 2585]
      ((lg00CkptFull.slotPair lg00Cert.weight 2578).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 2574).1.poly)
      2 [0] = true := by
  decide +kernel

theorem lg00FullPrt_p289_2 :
    realPart lg00Cert.weight lg00Cert.cfgFull [0, 2585]
      ((lg00CkptFull.slotPair lg00Cert.weight 2578).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 2574).1.poly)
      2 = some ([], 0) := by
  decide +kernel

theorem lg00FullCv_p289_3 :
    coverOk lg00Cert.cfgFull [0, 2585] 3 [[0]] = true := by
  decide +kernel

end KAM.LG00Cert
