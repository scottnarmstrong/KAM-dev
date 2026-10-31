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
public import KAM.LG00Cert.Full.T1046
public import KAM.LG00Cert.Full.T1047
public import KAM.LG00Cert.Full.T1048
public import KAM.LG00Cert.Kernel.PlanSplit
public import KAM.LG00Cert.Kernel.SegFast
public import KAM.LG00Cert.Kernel.WitMemo
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Full stage, module 1049 (generated)

Pieces: Cp654_2_10 (chunk), Cp654_2_11 (chunk), Cp654_2_12 (chunk), Hp654_2 (head), Rp654_2 (part),
  Cvp654_3 (decide), Gp654_3_0 (group), Rp654_3 (part).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00FullCk_p654_2_10 :
    chunkOk lg00Cert.cfgFull lg00Cert.weight [0, 7230] 2 136 15000 lg00FullCh_p654_2_10 = true := by
  decide +kernel

theorem lg00FullCk_p654_2_11 :
    chunkOk lg00Cert.cfgFull lg00Cert.weight [0, 7230] 2 136 16500 lg00FullCh_p654_2_11 = true := by
  decide +kernel

theorem lg00FullCk_p654_2_12 :
    chunkOk lg00Cert.cfgFull lg00Cert.weight [0, 7230] 2 136 18000 lg00FullCh_p654_2_12 = true := by
  decide +kernel

theorem lg00FullHd_p654_2 :
    partHeadOk lg00Cert.cfgFull [0, 7230]
      ((lg00CkptFull.slotPair lg00Cert.weight 2807).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 7198).1.poly)
      2 128 136 0 (chunksLen [lg00FullCh_p654_2_0, lg00FullCh_p654_2_1, lg00FullCh_p654_2_2,
        lg00FullCh_p654_2_3, lg00FullCh_p654_2_4, lg00FullCh_p654_2_5, lg00FullCh_p654_2_6,
        lg00FullCh_p654_2_7, lg00FullCh_p654_2_8, lg00FullCh_p654_2_9, lg00FullCh_p654_2_10,
        lg00FullCh_p654_2_11, lg00FullCh_p654_2_12]) = true := by
  decide +kernel

theorem lg00FullPrt_p654_2 :
    realPart lg00Cert.weight lg00Cert.cfgFull [0, 7230]
      ((lg00CkptFull.slotPair lg00Cert.weight 2807).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 7198).1.poly)
      2 = some (chunksPart lg00Cert.weight 128 136 [lg00FullCh_p654_2_0, lg00FullCh_p654_2_1,
        lg00FullCh_p654_2_2, lg00FullCh_p654_2_3, lg00FullCh_p654_2_4, lg00FullCh_p654_2_5,
        lg00FullCh_p654_2_6, lg00FullCh_p654_2_7, lg00FullCh_p654_2_8, lg00FullCh_p654_2_9,
        lg00FullCh_p654_2_10, lg00FullCh_p654_2_11, lg00FullCh_p654_2_12]) :=
  realPart_of_chunks lg00FullHd_p654_2 (ChunksOk.cons lg00FullCk_p654_2_0 (ChunksOk.cons
    lg00FullCk_p654_2_1 (ChunksOk.cons lg00FullCk_p654_2_2 (ChunksOk.cons lg00FullCk_p654_2_3
    (ChunksOk.cons lg00FullCk_p654_2_4 (ChunksOk.cons lg00FullCk_p654_2_5 (ChunksOk.cons
    lg00FullCk_p654_2_6 (ChunksOk.cons lg00FullCk_p654_2_7 (ChunksOk.cons lg00FullCk_p654_2_8
    (ChunksOk.cons lg00FullCk_p654_2_9 (ChunksOk.cons lg00FullCk_p654_2_10 (ChunksOk.cons
    lg00FullCk_p654_2_11 (ChunksOk.cons lg00FullCk_p654_2_12 ChunksOk.nil)))))))))))))

theorem lg00FullCv_p654_3 :
    coverOk lg00Cert.cfgFull [0, 7230] 3 [[0]] = true := by
  decide +kernel

theorem lg00FullPg_p654_3_0 :
    groupOk lg00Cert.cfgFull [0, 7230]
      ((lg00CkptFull.slotPair lg00Cert.weight 2807).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 7198).1.poly)
      3 [0] = true := by
  decide +kernel

theorem lg00FullPrt_p654_3 :
    realPart lg00Cert.weight lg00Cert.cfgFull [0, 7230]
      ((lg00CkptFull.slotPair lg00Cert.weight 2807).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 7198).1.poly)
      3 = some ([], 0) := by
  decide +kernel

end KAM.LG00Cert
