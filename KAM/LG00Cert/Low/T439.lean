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
public import KAM.LG00Cert.Low.D7
public import KAM.LG00Cert.Low.T438
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Low stage, module 439 (generated)

Pieces: Cp268_0_2 (chunk), Hp268_0 (head), Rp268_0 (part), Cvp268_1 (decide), Gp268_1_0 (group),
  Rp268_1 (part), Cvp268_2 (decide), Gp268_2_0 (group), Rp268_2 (part), Cvp268_3 (decide),
  Gp268_3_0 (group).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00LowCk_p268_0_2 :
    chunkOk lg00Cert.cfgLow lg00Cert.weight [0, 1506] 0 57 3000 lg00LowCh_p268_0_2 = true := by
  decide +kernel

theorem lg00LowHd_p268_0 :
    partHeadOk lg00Cert.cfgLow [0, 1506]
      ((lg00CkptLow.slotPair lg00Cert.weight 849).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 1489).1.poly)
      0 128 57 0 (chunksLen [lg00LowCh_p268_0_0, lg00LowCh_p268_0_1, lg00LowCh_p268_0_2]) = true
    := by
  decide +kernel

theorem lg00LowPrt_p268_0 :
    realPart lg00Cert.weight lg00Cert.cfgLow [0, 1506]
      ((lg00CkptLow.slotPair lg00Cert.weight 849).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 1489).1.poly)
      0 = some (chunksPart lg00Cert.weight 128 57 [lg00LowCh_p268_0_0, lg00LowCh_p268_0_1,
        lg00LowCh_p268_0_2]) :=
  realPart_of_chunks lg00LowHd_p268_0 (ChunksOk.cons lg00LowCk_p268_0_0 (ChunksOk.cons
    lg00LowCk_p268_0_1 (ChunksOk.cons lg00LowCk_p268_0_2 ChunksOk.nil)))

theorem lg00LowCv_p268_1 :
    coverOk lg00Cert.cfgLow [0, 1506] 1 [[0]] = true := by
  decide +kernel

theorem lg00LowPg_p268_1_0 :
    groupOk lg00Cert.cfgLow [0, 1506]
      ((lg00CkptLow.slotPair lg00Cert.weight 849).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 1489).1.poly)
      1 [0] = true := by
  decide +kernel

theorem lg00LowPrt_p268_1 :
    realPart lg00Cert.weight lg00Cert.cfgLow [0, 1506]
      ((lg00CkptLow.slotPair lg00Cert.weight 849).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 1489).1.poly)
      1 = some ([], 0) := by
  decide +kernel

theorem lg00LowCv_p268_2 :
    coverOk lg00Cert.cfgLow [0, 1506] 2 [[0]] = true := by
  decide +kernel

theorem lg00LowPg_p268_2_0 :
    groupOk lg00Cert.cfgLow [0, 1506]
      ((lg00CkptLow.slotPair lg00Cert.weight 849).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 1489).1.poly)
      2 [0] = true := by
  decide +kernel

theorem lg00LowPrt_p268_2 :
    realPart lg00Cert.weight lg00Cert.cfgLow [0, 1506]
      ((lg00CkptLow.slotPair lg00Cert.weight 849).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 1489).1.poly)
      2 = some ([], 0) := by
  decide +kernel

theorem lg00LowCv_p268_3 :
    coverOk lg00Cert.cfgLow [0, 1506] 3 [[0]] = true := by
  decide +kernel

theorem lg00LowPg_p268_3_0 :
    groupOk lg00Cert.cfgLow [0, 1506]
      ((lg00CkptLow.slotPair lg00Cert.weight 849).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 1489).1.poly)
      3 [0] = true := by
  decide +kernel

end KAM.LG00Cert
