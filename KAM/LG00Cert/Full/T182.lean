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
public import KAM.LG00Cert.Full.D3
public import KAM.LG00Cert.Full.T179
public import KAM.LG00Cert.Full.T180
public import KAM.LG00Cert.Full.T181
public import KAM.LG00Cert.Kernel.PlanSplit
public import KAM.LG00Cert.Kernel.SegFast
public import KAM.LG00Cert.Kernel.WitMemo
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Full stage, module 182 (generated)

Pieces: Hp62_0 (head), Rp62_0 (part), Cvp62_1 (decide), Gp62_1_0 (group), Rp62_1 (part), Cvp62_2
  (decide), Gp62_2_0 (group), Rp62_2 (part), Cvp62_3 (decide), Gp62_3_0 (group).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00FullHd_p62_0 :
    partHeadOk lg00Cert.cfgFull [0, 309]
      ((lg00CkptFull.slotPair lg00Cert.weight 186).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 305).1.poly)
      0 128 116 0 (chunksLen [lg00FullCh_p62_0_0, lg00FullCh_p62_0_1, lg00FullCh_p62_0_2,
        lg00FullCh_p62_0_3, lg00FullCh_p62_0_4, lg00FullCh_p62_0_5, lg00FullCh_p62_0_6,
        lg00FullCh_p62_0_7, lg00FullCh_p62_0_8]) = true := by
  decide +kernel

theorem lg00FullPrt_p62_0 :
    realPart lg00Cert.weight lg00Cert.cfgFull [0, 309]
      ((lg00CkptFull.slotPair lg00Cert.weight 186).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 305).1.poly)
      0 = some (chunksPart lg00Cert.weight 128 116 [lg00FullCh_p62_0_0, lg00FullCh_p62_0_1,
        lg00FullCh_p62_0_2, lg00FullCh_p62_0_3, lg00FullCh_p62_0_4, lg00FullCh_p62_0_5,
        lg00FullCh_p62_0_6, lg00FullCh_p62_0_7, lg00FullCh_p62_0_8]) :=
  realPart_of_chunks lg00FullHd_p62_0 (ChunksOk.cons lg00FullCk_p62_0_0 (ChunksOk.cons
    lg00FullCk_p62_0_1 (ChunksOk.cons lg00FullCk_p62_0_2 (ChunksOk.cons lg00FullCk_p62_0_3
    (ChunksOk.cons lg00FullCk_p62_0_4 (ChunksOk.cons lg00FullCk_p62_0_5 (ChunksOk.cons
    lg00FullCk_p62_0_6 (ChunksOk.cons lg00FullCk_p62_0_7 (ChunksOk.cons lg00FullCk_p62_0_8
    ChunksOk.nil)))))))))

theorem lg00FullCv_p62_1 :
    coverOk lg00Cert.cfgFull [0, 309] 1 [[0]] = true := by
  decide +kernel

theorem lg00FullPg_p62_1_0 :
    groupOk lg00Cert.cfgFull [0, 309]
      ((lg00CkptFull.slotPair lg00Cert.weight 186).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 305).1.poly)
      1 [0] = true := by
  decide +kernel

theorem lg00FullPrt_p62_1 :
    realPart lg00Cert.weight lg00Cert.cfgFull [0, 309]
      ((lg00CkptFull.slotPair lg00Cert.weight 186).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 305).1.poly)
      1 = some ([], 0) := by
  decide +kernel

theorem lg00FullCv_p62_2 :
    coverOk lg00Cert.cfgFull [0, 309] 2 [[0]] = true := by
  decide +kernel

theorem lg00FullPg_p62_2_0 :
    groupOk lg00Cert.cfgFull [0, 309]
      ((lg00CkptFull.slotPair lg00Cert.weight 186).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 305).1.poly)
      2 [0] = true := by
  decide +kernel

theorem lg00FullPrt_p62_2 :
    realPart lg00Cert.weight lg00Cert.cfgFull [0, 309]
      ((lg00CkptFull.slotPair lg00Cert.weight 186).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 305).1.poly)
      2 = some ([], 0) := by
  decide +kernel

theorem lg00FullCv_p62_3 :
    coverOk lg00Cert.cfgFull [0, 309] 3 [[0]] = true := by
  decide +kernel

theorem lg00FullPg_p62_3_0 :
    groupOk lg00Cert.cfgFull [0, 309]
      ((lg00CkptFull.slotPair lg00Cert.weight 186).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 305).1.poly)
      3 [0] = true := by
  decide +kernel

end KAM.LG00Cert
