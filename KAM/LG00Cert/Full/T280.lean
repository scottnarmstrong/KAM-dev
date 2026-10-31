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
public import KAM.LG00Cert.Full.T278
public import KAM.LG00Cert.Full.T279
public import KAM.LG00Cert.Kernel.PlanSplit
public import KAM.LG00Cert.Kernel.SegFast
public import KAM.LG00Cert.Kernel.WitMemo
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Full stage, module 280 (generated)

Pieces: Cp188_0_7 (chunk), Cp188_0_8 (chunk), Cp188_0_9 (chunk), Hp188_0 (head), Rp188_0 (part),
  Cvp188_1 (decide), Gp188_1_0 (group).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00FullCk_p188_0_7 :
    chunkOk lg00Cert.cfgFull lg00Cert.weight [0, 1503] 0 120 10500 lg00FullCh_p188_0_7 = true := by
  decide +kernel

theorem lg00FullCk_p188_0_8 :
    chunkOk lg00Cert.cfgFull lg00Cert.weight [0, 1503] 0 120 12000 lg00FullCh_p188_0_8 = true := by
  decide +kernel

theorem lg00FullCk_p188_0_9 :
    chunkOk lg00Cert.cfgFull lg00Cert.weight [0, 1503] 0 120 13500 lg00FullCh_p188_0_9 = true := by
  decide +kernel

theorem lg00FullHd_p188_0 :
    partHeadOk lg00Cert.cfgFull [0, 1503]
      ((lg00CkptFull.slotPair lg00Cert.weight 850).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 1485).1.poly)
      0 128 120 0 (chunksLen [lg00FullCh_p188_0_0, lg00FullCh_p188_0_1, lg00FullCh_p188_0_2,
        lg00FullCh_p188_0_3, lg00FullCh_p188_0_4, lg00FullCh_p188_0_5, lg00FullCh_p188_0_6,
        lg00FullCh_p188_0_7, lg00FullCh_p188_0_8, lg00FullCh_p188_0_9]) = true := by
  decide +kernel

theorem lg00FullPrt_p188_0 :
    realPart lg00Cert.weight lg00Cert.cfgFull [0, 1503]
      ((lg00CkptFull.slotPair lg00Cert.weight 850).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 1485).1.poly)
      0 = some (chunksPart lg00Cert.weight 128 120 [lg00FullCh_p188_0_0, lg00FullCh_p188_0_1,
        lg00FullCh_p188_0_2, lg00FullCh_p188_0_3, lg00FullCh_p188_0_4, lg00FullCh_p188_0_5,
        lg00FullCh_p188_0_6, lg00FullCh_p188_0_7, lg00FullCh_p188_0_8, lg00FullCh_p188_0_9]) :=
  realPart_of_chunks lg00FullHd_p188_0 (ChunksOk.cons lg00FullCk_p188_0_0 (ChunksOk.cons
    lg00FullCk_p188_0_1 (ChunksOk.cons lg00FullCk_p188_0_2 (ChunksOk.cons lg00FullCk_p188_0_3
    (ChunksOk.cons lg00FullCk_p188_0_4 (ChunksOk.cons lg00FullCk_p188_0_5 (ChunksOk.cons
    lg00FullCk_p188_0_6 (ChunksOk.cons lg00FullCk_p188_0_7 (ChunksOk.cons lg00FullCk_p188_0_8
    (ChunksOk.cons lg00FullCk_p188_0_9 ChunksOk.nil))))))))))

theorem lg00FullCv_p188_1 :
    coverOk lg00Cert.cfgFull [0, 1503] 1 [[0]] = true := by
  decide +kernel

theorem lg00FullPg_p188_1_0 :
    groupOk lg00Cert.cfgFull [0, 1503]
      ((lg00CkptFull.slotPair lg00Cert.weight 850).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 1485).1.poly)
      1 [0] = true := by
  decide +kernel

end KAM.LG00Cert
