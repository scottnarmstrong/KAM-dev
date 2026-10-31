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
public import KAM.LG00Cert.Full.D26
public import KAM.LG00Cert.Full.T1058
public import KAM.LG00Cert.Full.T1059
public import KAM.LG00Cert.Full.T1060
public import KAM.LG00Cert.Kernel.PlanSplit
public import KAM.LG00Cert.Kernel.SegFast
public import KAM.LG00Cert.Kernel.WitMemo
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Full stage, module 1061 (generated)

Pieces: Cp656_0_11 (chunk), Cp656_0_12 (chunk), Hp656_0 (head), Rp656_0 (part), Cvp656_1 (decide),
  Gp656_1_0 (group), Rp656_1 (part), Cvp656_2 (decide), Gp656_2_0 (group).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00FullCk_p656_0_11 :
    chunkOk lg00Cert.cfgFull lg00Cert.weight [0, 7232] 0 137 16500 lg00FullCh_p656_0_11 = true := by
  decide +kernel

theorem lg00FullCk_p656_0_12 :
    chunkOk lg00Cert.cfgFull lg00Cert.weight [0, 7232] 0 137 18000 lg00FullCh_p656_0_12 = true := by
  decide +kernel

theorem lg00FullHd_p656_0 :
    partHeadOk lg00Cert.cfgFull [0, 7232]
      ((lg00CkptFull.slotPair lg00Cert.weight 2808).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 7197).1.poly)
      0 128 137 0 (chunksLen [lg00FullCh_p656_0_0, lg00FullCh_p656_0_1, lg00FullCh_p656_0_2,
        lg00FullCh_p656_0_3, lg00FullCh_p656_0_4, lg00FullCh_p656_0_5, lg00FullCh_p656_0_6,
        lg00FullCh_p656_0_7, lg00FullCh_p656_0_8, lg00FullCh_p656_0_9, lg00FullCh_p656_0_10,
        lg00FullCh_p656_0_11, lg00FullCh_p656_0_12]) = true := by
  decide +kernel

theorem lg00FullPrt_p656_0 :
    realPart lg00Cert.weight lg00Cert.cfgFull [0, 7232]
      ((lg00CkptFull.slotPair lg00Cert.weight 2808).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 7197).1.poly)
      0 = some (chunksPart lg00Cert.weight 128 137 [lg00FullCh_p656_0_0, lg00FullCh_p656_0_1,
        lg00FullCh_p656_0_2, lg00FullCh_p656_0_3, lg00FullCh_p656_0_4, lg00FullCh_p656_0_5,
        lg00FullCh_p656_0_6, lg00FullCh_p656_0_7, lg00FullCh_p656_0_8, lg00FullCh_p656_0_9,
        lg00FullCh_p656_0_10, lg00FullCh_p656_0_11, lg00FullCh_p656_0_12]) :=
  realPart_of_chunks lg00FullHd_p656_0 (ChunksOk.cons lg00FullCk_p656_0_0 (ChunksOk.cons
    lg00FullCk_p656_0_1 (ChunksOk.cons lg00FullCk_p656_0_2 (ChunksOk.cons lg00FullCk_p656_0_3
    (ChunksOk.cons lg00FullCk_p656_0_4 (ChunksOk.cons lg00FullCk_p656_0_5 (ChunksOk.cons
    lg00FullCk_p656_0_6 (ChunksOk.cons lg00FullCk_p656_0_7 (ChunksOk.cons lg00FullCk_p656_0_8
    (ChunksOk.cons lg00FullCk_p656_0_9 (ChunksOk.cons lg00FullCk_p656_0_10 (ChunksOk.cons
    lg00FullCk_p656_0_11 (ChunksOk.cons lg00FullCk_p656_0_12 ChunksOk.nil)))))))))))))

theorem lg00FullCv_p656_1 :
    coverOk lg00Cert.cfgFull [0, 7232] 1 [[0]] = true := by
  decide +kernel

theorem lg00FullPg_p656_1_0 :
    groupOk lg00Cert.cfgFull [0, 7232]
      ((lg00CkptFull.slotPair lg00Cert.weight 2808).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 7197).1.poly)
      1 [0] = true := by
  decide +kernel

theorem lg00FullPrt_p656_1 :
    realPart lg00Cert.weight lg00Cert.cfgFull [0, 7232]
      ((lg00CkptFull.slotPair lg00Cert.weight 2808).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 7197).1.poly)
      1 = some ([], 0) := by
  decide +kernel

theorem lg00FullCv_p656_2 :
    coverOk lg00Cert.cfgFull [0, 7232] 2 [[0]] = true := by
  decide +kernel

theorem lg00FullPg_p656_2_0 :
    groupOk lg00Cert.cfgFull [0, 7232]
      ((lg00CkptFull.slotPair lg00Cert.weight 2808).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 7197).1.poly)
      2 [0] = true := by
  decide +kernel

end KAM.LG00Cert
