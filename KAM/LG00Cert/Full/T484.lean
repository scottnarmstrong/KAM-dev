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
public import KAM.LG00Cert.Full.D14
public import KAM.LG00Cert.Full.T482
public import KAM.LG00Cert.Full.T483
public import KAM.LG00Cert.Kernel.PlanSplit
public import KAM.LG00Cert.Kernel.SegFast
public import KAM.LG00Cert.Kernel.WitMemo
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Full stage, module 484 (generated)

Pieces: Cp311_0_7 (chunk), Cp311_0_8 (chunk), Hp311_0 (head), Rp311_0 (part), Cvp311_1 (decide),
  Gp311_1_0 (group), Rp311_1 (part), Cvp311_2 (decide), Gp311_2_0 (group).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00FullCk_p311_0_7 :
    chunkOk lg00Cert.cfgFull lg00Cert.weight [0, 2710] 0 110 10500 lg00FullCh_p311_0_7 = true := by
  decide +kernel

theorem lg00FullCk_p311_0_8 :
    chunkOk lg00Cert.cfgFull lg00Cert.weight [0, 2710] 0 110 12000 lg00FullCh_p311_0_8 = true := by
  decide +kernel

theorem lg00FullHd_p311_0 :
    partHeadOk lg00Cert.cfgFull [0, 2710]
      ((lg00CkptFull.slotPair lg00Cert.weight 2588).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 2704).1.poly)
      0 128 110 12091 (chunksLen [lg00FullCh_p311_0_0, lg00FullCh_p311_0_1, lg00FullCh_p311_0_2,
        lg00FullCh_p311_0_3, lg00FullCh_p311_0_4, lg00FullCh_p311_0_5, lg00FullCh_p311_0_6,
        lg00FullCh_p311_0_7, lg00FullCh_p311_0_8]) = true := by
  decide +kernel

theorem lg00FullPrt_p311_0 :
    realPart lg00Cert.weight lg00Cert.cfgFull [0, 2710]
      ((lg00CkptFull.slotPair lg00Cert.weight 2588).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 2704).1.poly)
      0 = some (chunksPart lg00Cert.weight 128 110 [lg00FullCh_p311_0_0, lg00FullCh_p311_0_1,
        lg00FullCh_p311_0_2, lg00FullCh_p311_0_3, lg00FullCh_p311_0_4, lg00FullCh_p311_0_5,
        lg00FullCh_p311_0_6, lg00FullCh_p311_0_7, lg00FullCh_p311_0_8]) :=
  realPart_of_chunks lg00FullHd_p311_0 (ChunksOk.cons lg00FullCk_p311_0_0 (ChunksOk.cons
    lg00FullCk_p311_0_1 (ChunksOk.cons lg00FullCk_p311_0_2 (ChunksOk.cons lg00FullCk_p311_0_3
    (ChunksOk.cons lg00FullCk_p311_0_4 (ChunksOk.cons lg00FullCk_p311_0_5 (ChunksOk.cons
    lg00FullCk_p311_0_6 (ChunksOk.cons lg00FullCk_p311_0_7 (ChunksOk.cons lg00FullCk_p311_0_8
    ChunksOk.nil)))))))))

theorem lg00FullCv_p311_1 :
    coverOk lg00Cert.cfgFull [0, 2710] 1 [[0]] = true := by
  decide +kernel

theorem lg00FullPg_p311_1_0 :
    groupOk lg00Cert.cfgFull [0, 2710]
      ((lg00CkptFull.slotPair lg00Cert.weight 2588).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 2704).1.poly)
      1 [0] = true := by
  decide +kernel

theorem lg00FullPrt_p311_1 :
    realPart lg00Cert.weight lg00Cert.cfgFull [0, 2710]
      ((lg00CkptFull.slotPair lg00Cert.weight 2588).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 2704).1.poly)
      1 = some ([], 0) := by
  decide +kernel

theorem lg00FullCv_p311_2 :
    coverOk lg00Cert.cfgFull [0, 2710] 2 [[0]] = true := by
  decide +kernel

theorem lg00FullPg_p311_2_0 :
    groupOk lg00Cert.cfgFull [0, 2710]
      ((lg00CkptFull.slotPair lg00Cert.weight 2588).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 2704).1.poly)
      2 [0] = true := by
  decide +kernel

end KAM.LG00Cert
