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
public import KAM.LG00Cert.Full.D7
public import KAM.LG00Cert.Full.D8
public import KAM.LG00Cert.Kernel.PlanSplit
public import KAM.LG00Cert.Kernel.SegFast
public import KAM.LG00Cert.Kernel.WitMemo
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Full stage, module 174 (generated)

Pieces: Cp185_0_0 (chunk), Cp185_0_1 (chunk), Cp185_0_2 (chunk), Cp185_0_3 (chunk), Cp185_0_4
  (chunk), Cp185_0_5 (chunk), Cp185_0_6 (chunk), Cp185_0_7 (chunk), Cp185_0_8 (chunk), Hp185_0
  (head), Rp185_0 (part), Cvp185_1 (decide), Gp185_1_0 (group), Rp185_1 (part), Cvp185_2 (decide),
  Gp185_2_0 (group).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00FullCk_p185_0_0 :
    chunkOk lg00Cert.cfgFull lg00Cert.weight [0, 1500] 0 115 0 lg00FullCh_p185_0_0 = true := by
  decide +kernel

theorem lg00FullCk_p185_0_1 :
    chunkOk lg00Cert.cfgFull lg00Cert.weight [0, 1500] 0 115 1500 lg00FullCh_p185_0_1 = true := by
  decide +kernel

theorem lg00FullCk_p185_0_2 :
    chunkOk lg00Cert.cfgFull lg00Cert.weight [0, 1500] 0 115 3000 lg00FullCh_p185_0_2 = true := by
  decide +kernel

theorem lg00FullCk_p185_0_3 :
    chunkOk lg00Cert.cfgFull lg00Cert.weight [0, 1500] 0 115 4500 lg00FullCh_p185_0_3 = true := by
  decide +kernel

theorem lg00FullCk_p185_0_4 :
    chunkOk lg00Cert.cfgFull lg00Cert.weight [0, 1500] 0 115 6000 lg00FullCh_p185_0_4 = true := by
  decide +kernel

theorem lg00FullCk_p185_0_5 :
    chunkOk lg00Cert.cfgFull lg00Cert.weight [0, 1500] 0 115 7500 lg00FullCh_p185_0_5 = true := by
  decide +kernel

theorem lg00FullCk_p185_0_6 :
    chunkOk lg00Cert.cfgFull lg00Cert.weight [0, 1500] 0 115 9000 lg00FullCh_p185_0_6 = true := by
  decide +kernel

theorem lg00FullCk_p185_0_7 :
    chunkOk lg00Cert.cfgFull lg00Cert.weight [0, 1500] 0 115 10500 lg00FullCh_p185_0_7 = true := by
  decide +kernel

theorem lg00FullCk_p185_0_8 :
    chunkOk lg00Cert.cfgFull lg00Cert.weight [0, 1500] 0 115 12000 lg00FullCh_p185_0_8 = true := by
  decide +kernel

theorem lg00FullHd_p185_0 :
    partHeadOk lg00Cert.cfgFull [0, 1500]
      ((lg00CkptFull.slotPair lg00Cert.weight 849).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 1485).1.poly)
      0 128 115 0 (chunksLen [lg00FullCh_p185_0_0, lg00FullCh_p185_0_1, lg00FullCh_p185_0_2,
        lg00FullCh_p185_0_3, lg00FullCh_p185_0_4, lg00FullCh_p185_0_5, lg00FullCh_p185_0_6,
        lg00FullCh_p185_0_7, lg00FullCh_p185_0_8]) = true := by
  decide +kernel

theorem lg00FullPrt_p185_0 :
    realPart lg00Cert.weight lg00Cert.cfgFull [0, 1500]
      ((lg00CkptFull.slotPair lg00Cert.weight 849).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 1485).1.poly)
      0 = some (chunksPart lg00Cert.weight 128 115 [lg00FullCh_p185_0_0, lg00FullCh_p185_0_1,
        lg00FullCh_p185_0_2, lg00FullCh_p185_0_3, lg00FullCh_p185_0_4, lg00FullCh_p185_0_5,
        lg00FullCh_p185_0_6, lg00FullCh_p185_0_7, lg00FullCh_p185_0_8]) :=
  realPart_of_chunks lg00FullHd_p185_0 (ChunksOk.cons lg00FullCk_p185_0_0 (ChunksOk.cons
    lg00FullCk_p185_0_1 (ChunksOk.cons lg00FullCk_p185_0_2 (ChunksOk.cons lg00FullCk_p185_0_3
    (ChunksOk.cons lg00FullCk_p185_0_4 (ChunksOk.cons lg00FullCk_p185_0_5 (ChunksOk.cons
    lg00FullCk_p185_0_6 (ChunksOk.cons lg00FullCk_p185_0_7 (ChunksOk.cons lg00FullCk_p185_0_8
    ChunksOk.nil)))))))))

theorem lg00FullCv_p185_1 :
    coverOk lg00Cert.cfgFull [0, 1500] 1 [[0]] = true := by
  decide +kernel

theorem lg00FullPg_p185_1_0 :
    groupOk lg00Cert.cfgFull [0, 1500]
      ((lg00CkptFull.slotPair lg00Cert.weight 849).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 1485).1.poly)
      1 [0] = true := by
  decide +kernel

theorem lg00FullPrt_p185_1 :
    realPart lg00Cert.weight lg00Cert.cfgFull [0, 1500]
      ((lg00CkptFull.slotPair lg00Cert.weight 849).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 1485).1.poly)
      1 = some ([], 0) := by
  decide +kernel

theorem lg00FullCv_p185_2 :
    coverOk lg00Cert.cfgFull [0, 1500] 2 [[0]] = true := by
  decide +kernel

theorem lg00FullPg_p185_2_0 :
    groupOk lg00Cert.cfgFull [0, 1500]
      ((lg00CkptFull.slotPair lg00Cert.weight 849).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 1485).1.poly)
      2 [0] = true := by
  decide +kernel

end KAM.LG00Cert
