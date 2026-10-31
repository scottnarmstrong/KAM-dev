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
public import KAM.LG00Cert.Kernel.PlanSplit
public import KAM.LG00Cert.Kernel.SegFast
public import KAM.LG00Cert.Kernel.WitMemo
public import KAM.LG00Cert.Low.Ckpt
public import KAM.LG00Cert.Low.D13
public import KAM.LG00Cert.Low.T833
public import KAM.LG00Cert.Low.T834
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Low stage, module 835 (generated)

Pieces: Hp474_0 (head), Rp474_0 (part), Cvp474_1 (decide), Gp474_1_0 (group), Rp474_1 (part),
  Cvp474_2 (decide), Gp474_2_0 (group), Rp474_2 (part), Cvp474_3 (decide), Gp474_3_0 (group).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00LowHd_p474_0 :
    partHeadOk lg00Cert.cfgLow [0, 2774]
      ((lg00CkptLow.slotPair lg00Cert.weight 2773).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 2773).1.poly)
      0 128 104 0 (chunksLen [lg00LowCh_p474_0_0, lg00LowCh_p474_0_1, lg00LowCh_p474_0_2,
        lg00LowCh_p474_0_3, lg00LowCh_p474_0_4, lg00LowCh_p474_0_5, lg00LowCh_p474_0_6,
        lg00LowCh_p474_0_7]) = true := by
  decide +kernel

theorem lg00LowPrt_p474_0 :
    realPart lg00Cert.weight lg00Cert.cfgLow [0, 2774]
      ((lg00CkptLow.slotPair lg00Cert.weight 2773).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 2773).1.poly)
      0 = some (chunksPart lg00Cert.weight 128 104 [lg00LowCh_p474_0_0, lg00LowCh_p474_0_1,
        lg00LowCh_p474_0_2, lg00LowCh_p474_0_3, lg00LowCh_p474_0_4, lg00LowCh_p474_0_5,
        lg00LowCh_p474_0_6, lg00LowCh_p474_0_7]) :=
  realPart_of_chunks lg00LowHd_p474_0 (ChunksOk.cons lg00LowCk_p474_0_0 (ChunksOk.cons
    lg00LowCk_p474_0_1 (ChunksOk.cons lg00LowCk_p474_0_2 (ChunksOk.cons lg00LowCk_p474_0_3
    (ChunksOk.cons lg00LowCk_p474_0_4 (ChunksOk.cons lg00LowCk_p474_0_5 (ChunksOk.cons
    lg00LowCk_p474_0_6 (ChunksOk.cons lg00LowCk_p474_0_7 ChunksOk.nil))))))))

theorem lg00LowCv_p474_1 :
    coverOk lg00Cert.cfgLow [0, 2774] 1 [[0]] = true := by
  decide +kernel

theorem lg00LowPg_p474_1_0 :
    groupOk lg00Cert.cfgLow [0, 2774]
      ((lg00CkptLow.slotPair lg00Cert.weight 2773).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 2773).1.poly)
      1 [0] = true := by
  decide +kernel

theorem lg00LowPrt_p474_1 :
    realPart lg00Cert.weight lg00Cert.cfgLow [0, 2774]
      ((lg00CkptLow.slotPair lg00Cert.weight 2773).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 2773).1.poly)
      1 = some ([], 0) := by
  decide +kernel

theorem lg00LowCv_p474_2 :
    coverOk lg00Cert.cfgLow [0, 2774] 2 [[0]] = true := by
  decide +kernel

theorem lg00LowPg_p474_2_0 :
    groupOk lg00Cert.cfgLow [0, 2774]
      ((lg00CkptLow.slotPair lg00Cert.weight 2773).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 2773).1.poly)
      2 [0] = true := by
  decide +kernel

theorem lg00LowPrt_p474_2 :
    realPart lg00Cert.weight lg00Cert.cfgLow [0, 2774]
      ((lg00CkptLow.slotPair lg00Cert.weight 2773).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 2773).1.poly)
      2 = some ([], 0) := by
  decide +kernel

theorem lg00LowCv_p474_3 :
    coverOk lg00Cert.cfgLow [0, 2774] 3 [[0]] = true := by
  decide +kernel

theorem lg00LowPg_p474_3_0 :
    groupOk lg00Cert.cfgLow [0, 2774]
      ((lg00CkptLow.slotPair lg00Cert.weight 2773).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 2773).1.poly)
      3 [0] = true := by
  decide +kernel

end KAM.LG00Cert
