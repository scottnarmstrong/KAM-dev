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
public import KAM.LG00Cert.Full.T177
public import KAM.LG00Cert.Full.T274
public import KAM.LG00Cert.Kernel.PlanSplit
public import KAM.LG00Cert.Kernel.SegFast
public import KAM.LG00Cert.Kernel.WitMemo
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Full stage, module 275 (generated)

Pieces: Cp187_2_8 (chunk), Hp187_2 (head), Rp187_2 (part), Cvp187_3 (decide), Gp187_3_0 (group),
  Rp187_3 (part).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00FullCk_p187_2_8 :
    chunkOk lg00Cert.cfgFull lg00Cert.weight [0, 1502] 2 115 12000 lg00FullCh_p187_2_8 = true := by
  decide +kernel

theorem lg00FullHd_p187_2 :
    partHeadOk lg00Cert.cfgFull [0, 1502]
      ((lg00CkptFull.slotPair lg00Cert.weight 849).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 1487).1.poly)
      2 128 115 0 (chunksLen [lg00FullCh_p187_2_0, lg00FullCh_p187_2_1, lg00FullCh_p187_2_2,
        lg00FullCh_p187_2_3, lg00FullCh_p187_2_4, lg00FullCh_p187_2_5, lg00FullCh_p187_2_6,
        lg00FullCh_p187_2_7, lg00FullCh_p187_2_8]) = true := by
  decide +kernel

theorem lg00FullPrt_p187_2 :
    realPart lg00Cert.weight lg00Cert.cfgFull [0, 1502]
      ((lg00CkptFull.slotPair lg00Cert.weight 849).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 1487).1.poly)
      2 = some (chunksPart lg00Cert.weight 128 115 [lg00FullCh_p187_2_0, lg00FullCh_p187_2_1,
        lg00FullCh_p187_2_2, lg00FullCh_p187_2_3, lg00FullCh_p187_2_4, lg00FullCh_p187_2_5,
        lg00FullCh_p187_2_6, lg00FullCh_p187_2_7, lg00FullCh_p187_2_8]) :=
  realPart_of_chunks lg00FullHd_p187_2 (ChunksOk.cons lg00FullCk_p187_2_0 (ChunksOk.cons
    lg00FullCk_p187_2_1 (ChunksOk.cons lg00FullCk_p187_2_2 (ChunksOk.cons lg00FullCk_p187_2_3
    (ChunksOk.cons lg00FullCk_p187_2_4 (ChunksOk.cons lg00FullCk_p187_2_5 (ChunksOk.cons
    lg00FullCk_p187_2_6 (ChunksOk.cons lg00FullCk_p187_2_7 (ChunksOk.cons lg00FullCk_p187_2_8
    ChunksOk.nil)))))))))

theorem lg00FullCv_p187_3 :
    coverOk lg00Cert.cfgFull [0, 1502] 3 [[0]] = true := by
  decide +kernel

theorem lg00FullPg_p187_3_0 :
    groupOk lg00Cert.cfgFull [0, 1502]
      ((lg00CkptFull.slotPair lg00Cert.weight 849).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 1487).1.poly)
      3 [0] = true := by
  decide +kernel

theorem lg00FullPrt_p187_3 :
    realPart lg00Cert.weight lg00Cert.cfgFull [0, 1502]
      ((lg00CkptFull.slotPair lg00Cert.weight 849).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 1487).1.poly)
      3 = some ([], 0) := by
  decide +kernel

end KAM.LG00Cert
