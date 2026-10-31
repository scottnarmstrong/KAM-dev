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
public import KAM.LG00Cert.Full.D20
public import KAM.LG00Cert.Full.T794
public import KAM.LG00Cert.Full.T795
public import KAM.LG00Cert.Kernel.PlanSplit
public import KAM.LG00Cert.Kernel.SegFast
public import KAM.LG00Cert.Kernel.WitMemo
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Full stage, module 796 (generated)

Pieces: Hp496_0 (head), Rp496_0 (part), Cvp496_1 (decide), Gp496_1_0 (group), Rp496_1 (part),
  Cvp496_2 (decide), Gp496_2_0 (group), Rp496_2 (part), Cvp496_3 (decide), Gp496_3_0 (group).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00FullHd_p496_0 :
    partHeadOk lg00Cert.cfgFull [0, 5089]
      ((lg00CkptFull.slotPair lg00Cert.weight 4559).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 5074).1.poly)
      0 128 101 0 (chunksLen [lg00FullCh_p496_0_0, lg00FullCh_p496_0_1, lg00FullCh_p496_0_2,
        lg00FullCh_p496_0_3, lg00FullCh_p496_0_4, lg00FullCh_p496_0_5, lg00FullCh_p496_0_6]) = true
    := by
  decide +kernel

theorem lg00FullPrt_p496_0 :
    realPart lg00Cert.weight lg00Cert.cfgFull [0, 5089]
      ((lg00CkptFull.slotPair lg00Cert.weight 4559).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 5074).1.poly)
      0 = some (chunksPart lg00Cert.weight 128 101 [lg00FullCh_p496_0_0, lg00FullCh_p496_0_1,
        lg00FullCh_p496_0_2, lg00FullCh_p496_0_3, lg00FullCh_p496_0_4, lg00FullCh_p496_0_5,
        lg00FullCh_p496_0_6]) :=
  realPart_of_chunks lg00FullHd_p496_0 (ChunksOk.cons lg00FullCk_p496_0_0 (ChunksOk.cons
    lg00FullCk_p496_0_1 (ChunksOk.cons lg00FullCk_p496_0_2 (ChunksOk.cons lg00FullCk_p496_0_3
    (ChunksOk.cons lg00FullCk_p496_0_4 (ChunksOk.cons lg00FullCk_p496_0_5 (ChunksOk.cons
    lg00FullCk_p496_0_6 ChunksOk.nil)))))))

theorem lg00FullCv_p496_1 :
    coverOk lg00Cert.cfgFull [0, 5089] 1 [[0]] = true := by
  decide +kernel

theorem lg00FullPg_p496_1_0 :
    groupOk lg00Cert.cfgFull [0, 5089]
      ((lg00CkptFull.slotPair lg00Cert.weight 4559).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 5074).1.poly)
      1 [0] = true := by
  decide +kernel

theorem lg00FullPrt_p496_1 :
    realPart lg00Cert.weight lg00Cert.cfgFull [0, 5089]
      ((lg00CkptFull.slotPair lg00Cert.weight 4559).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 5074).1.poly)
      1 = some ([], 0) := by
  decide +kernel

theorem lg00FullCv_p496_2 :
    coverOk lg00Cert.cfgFull [0, 5089] 2 [[0]] = true := by
  decide +kernel

theorem lg00FullPg_p496_2_0 :
    groupOk lg00Cert.cfgFull [0, 5089]
      ((lg00CkptFull.slotPair lg00Cert.weight 4559).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 5074).1.poly)
      2 [0] = true := by
  decide +kernel

theorem lg00FullPrt_p496_2 :
    realPart lg00Cert.weight lg00Cert.cfgFull [0, 5089]
      ((lg00CkptFull.slotPair lg00Cert.weight 4559).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 5074).1.poly)
      2 = some ([], 0) := by
  decide +kernel

theorem lg00FullCv_p496_3 :
    coverOk lg00Cert.cfgFull [0, 5089] 3 [[0]] = true := by
  decide +kernel

theorem lg00FullPg_p496_3_0 :
    groupOk lg00Cert.cfgFull [0, 5089]
      ((lg00CkptFull.slotPair lg00Cert.weight 4559).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 5074).1.poly)
      3 [0] = true := by
  decide +kernel

end KAM.LG00Cert
