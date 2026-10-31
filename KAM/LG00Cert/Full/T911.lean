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
public import KAM.LG00Cert.Full.D21
public import KAM.LG00Cert.Full.D22
public import KAM.LG00Cert.Full.T909
public import KAM.LG00Cert.Full.T910
public import KAM.LG00Cert.Kernel.PlanSplit
public import KAM.LG00Cert.Kernel.SegFast
public import KAM.LG00Cert.Kernel.WitMemo
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Full stage, module 911 (generated)

Pieces: Cp579_0_7 (chunk), Cp579_0_8 (chunk), Cp579_0_9 (chunk), Hp579_0 (head), Rp579_0 (part),
  Cvp579_1 (decide), Gp579_1_0 (group), Rp579_1 (part).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00FullCk_p579_0_7 :
    chunkOk lg00Cert.cfgFull lg00Cert.weight [0, 6228] 0 118 10500 lg00FullCh_p579_0_7 = true := by
  decide +kernel

theorem lg00FullCk_p579_0_8 :
    chunkOk lg00Cert.cfgFull lg00Cert.weight [0, 6228] 0 118 12000 lg00FullCh_p579_0_8 = true := by
  decide +kernel

theorem lg00FullCk_p579_0_9 :
    chunkOk lg00Cert.cfgFull lg00Cert.weight [0, 6228] 0 118 13500 lg00FullCh_p579_0_9 = true := by
  decide +kernel

theorem lg00FullHd_p579_0 :
    partHeadOk lg00Cert.cfgFull [0, 6228]
      ((lg00CkptFull.slotPair lg00Cert.weight 5150).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 6213).1.poly)
      0 128 118 0 (chunksLen [lg00FullCh_p579_0_0, lg00FullCh_p579_0_1, lg00FullCh_p579_0_2,
        lg00FullCh_p579_0_3, lg00FullCh_p579_0_4, lg00FullCh_p579_0_5, lg00FullCh_p579_0_6,
        lg00FullCh_p579_0_7, lg00FullCh_p579_0_8, lg00FullCh_p579_0_9]) = true := by
  decide +kernel

theorem lg00FullPrt_p579_0 :
    realPart lg00Cert.weight lg00Cert.cfgFull [0, 6228]
      ((lg00CkptFull.slotPair lg00Cert.weight 5150).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 6213).1.poly)
      0 = some (chunksPart lg00Cert.weight 128 118 [lg00FullCh_p579_0_0, lg00FullCh_p579_0_1,
        lg00FullCh_p579_0_2, lg00FullCh_p579_0_3, lg00FullCh_p579_0_4, lg00FullCh_p579_0_5,
        lg00FullCh_p579_0_6, lg00FullCh_p579_0_7, lg00FullCh_p579_0_8, lg00FullCh_p579_0_9]) :=
  realPart_of_chunks lg00FullHd_p579_0 (ChunksOk.cons lg00FullCk_p579_0_0 (ChunksOk.cons
    lg00FullCk_p579_0_1 (ChunksOk.cons lg00FullCk_p579_0_2 (ChunksOk.cons lg00FullCk_p579_0_3
    (ChunksOk.cons lg00FullCk_p579_0_4 (ChunksOk.cons lg00FullCk_p579_0_5 (ChunksOk.cons
    lg00FullCk_p579_0_6 (ChunksOk.cons lg00FullCk_p579_0_7 (ChunksOk.cons lg00FullCk_p579_0_8
    (ChunksOk.cons lg00FullCk_p579_0_9 ChunksOk.nil))))))))))

theorem lg00FullCv_p579_1 :
    coverOk lg00Cert.cfgFull [0, 6228] 1 [[0]] = true := by
  decide +kernel

theorem lg00FullPg_p579_1_0 :
    groupOk lg00Cert.cfgFull [0, 6228]
      ((lg00CkptFull.slotPair lg00Cert.weight 5150).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 6213).1.poly)
      1 [0] = true := by
  decide +kernel

theorem lg00FullPrt_p579_1 :
    realPart lg00Cert.weight lg00Cert.cfgFull [0, 6228]
      ((lg00CkptFull.slotPair lg00Cert.weight 5150).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 6213).1.poly)
      1 = some ([], 0) := by
  decide +kernel

end KAM.LG00Cert
