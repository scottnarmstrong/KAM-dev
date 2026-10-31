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
public import KAM.LG00Cert.Full.D25
public import KAM.LG00Cert.Full.D26
public import KAM.LG00Cert.Full.T1052
public import KAM.LG00Cert.Full.T1053
public import KAM.LG00Cert.Full.T1054
public import KAM.LG00Cert.Kernel.PlanSplit
public import KAM.LG00Cert.Kernel.SegFast
public import KAM.LG00Cert.Kernel.WitMemo
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Full stage, module 1055 (generated)

Pieces: Cp655_2_10 (chunk), Cp655_2_11 (chunk), Cp655_2_12 (chunk), Hp655_2 (head), Rp655_2 (part),
  Cvp655_3 (decide), Gp655_3_0 (group).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00FullCk_p655_2_10 :
    chunkOk lg00Cert.cfgFull lg00Cert.weight [0, 7231] 2 137 15000 lg00FullCh_p655_2_10 = true := by
  decide +kernel

theorem lg00FullCk_p655_2_11 :
    chunkOk lg00Cert.cfgFull lg00Cert.weight [0, 7231] 2 137 16500 lg00FullCh_p655_2_11 = true := by
  decide +kernel

theorem lg00FullCk_p655_2_12 :
    chunkOk lg00Cert.cfgFull lg00Cert.weight [0, 7231] 2 137 18000 lg00FullCh_p655_2_12 = true := by
  decide +kernel

theorem lg00FullHd_p655_2 :
    partHeadOk lg00Cert.cfgFull [0, 7231]
      ((lg00CkptFull.slotPair lg00Cert.weight 2807).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 7199).1.poly)
      2 128 137 0 (chunksLen [lg00FullCh_p655_2_0, lg00FullCh_p655_2_1, lg00FullCh_p655_2_2,
        lg00FullCh_p655_2_3, lg00FullCh_p655_2_4, lg00FullCh_p655_2_5, lg00FullCh_p655_2_6,
        lg00FullCh_p655_2_7, lg00FullCh_p655_2_8, lg00FullCh_p655_2_9, lg00FullCh_p655_2_10,
        lg00FullCh_p655_2_11, lg00FullCh_p655_2_12]) = true := by
  decide +kernel

theorem lg00FullPrt_p655_2 :
    realPart lg00Cert.weight lg00Cert.cfgFull [0, 7231]
      ((lg00CkptFull.slotPair lg00Cert.weight 2807).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 7199).1.poly)
      2 = some (chunksPart lg00Cert.weight 128 137 [lg00FullCh_p655_2_0, lg00FullCh_p655_2_1,
        lg00FullCh_p655_2_2, lg00FullCh_p655_2_3, lg00FullCh_p655_2_4, lg00FullCh_p655_2_5,
        lg00FullCh_p655_2_6, lg00FullCh_p655_2_7, lg00FullCh_p655_2_8, lg00FullCh_p655_2_9,
        lg00FullCh_p655_2_10, lg00FullCh_p655_2_11, lg00FullCh_p655_2_12]) :=
  realPart_of_chunks lg00FullHd_p655_2 (ChunksOk.cons lg00FullCk_p655_2_0 (ChunksOk.cons
    lg00FullCk_p655_2_1 (ChunksOk.cons lg00FullCk_p655_2_2 (ChunksOk.cons lg00FullCk_p655_2_3
    (ChunksOk.cons lg00FullCk_p655_2_4 (ChunksOk.cons lg00FullCk_p655_2_5 (ChunksOk.cons
    lg00FullCk_p655_2_6 (ChunksOk.cons lg00FullCk_p655_2_7 (ChunksOk.cons lg00FullCk_p655_2_8
    (ChunksOk.cons lg00FullCk_p655_2_9 (ChunksOk.cons lg00FullCk_p655_2_10 (ChunksOk.cons
    lg00FullCk_p655_2_11 (ChunksOk.cons lg00FullCk_p655_2_12 ChunksOk.nil)))))))))))))

theorem lg00FullCv_p655_3 :
    coverOk lg00Cert.cfgFull [0, 7231] 3 [[0]] = true := by
  decide +kernel

theorem lg00FullPg_p655_3_0 :
    groupOk lg00Cert.cfgFull [0, 7231]
      ((lg00CkptFull.slotPair lg00Cert.weight 2807).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 7199).1.poly)
      3 [0] = true := by
  decide +kernel

end KAM.LG00Cert
