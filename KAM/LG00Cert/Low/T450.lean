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
public import KAM.LG00Cert.Low.T449
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Low stage, module 450 (generated)

Pieces: Cp271_0_2 (chunk), Hp271_0 (head), Rp271_0 (part), Cvp271_1 (decide), Gp271_1_0 (group),
  Rp271_1 (part), Cvp271_2 (decide), Gp271_2_0 (group), Rp271_2 (part), Cvp271_3 (decide),
  Gp271_3_0 (group).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00LowCk_p271_0_2 :
    chunkOk lg00Cert.cfgLow lg00Cert.weight [0, 1509] 0 57 3000 lg00LowCh_p271_0_2 = true := by
  decide +kernel

theorem lg00LowHd_p271_0 :
    partHeadOk lg00Cert.cfgLow [0, 1509]
      ((lg00CkptLow.slotPair lg00Cert.weight 849).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 1490).1.poly)
      0 128 57 0 (chunksLen [lg00LowCh_p271_0_0, lg00LowCh_p271_0_1, lg00LowCh_p271_0_2]) = true
    := by
  decide +kernel

theorem lg00LowPrt_p271_0 :
    realPart lg00Cert.weight lg00Cert.cfgLow [0, 1509]
      ((lg00CkptLow.slotPair lg00Cert.weight 849).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 1490).1.poly)
      0 = some (chunksPart lg00Cert.weight 128 57 [lg00LowCh_p271_0_0, lg00LowCh_p271_0_1,
        lg00LowCh_p271_0_2]) :=
  realPart_of_chunks lg00LowHd_p271_0 (ChunksOk.cons lg00LowCk_p271_0_0 (ChunksOk.cons
    lg00LowCk_p271_0_1 (ChunksOk.cons lg00LowCk_p271_0_2 ChunksOk.nil)))

theorem lg00LowCv_p271_1 :
    coverOk lg00Cert.cfgLow [0, 1509] 1 [[0]] = true := by
  decide +kernel

theorem lg00LowPg_p271_1_0 :
    groupOk lg00Cert.cfgLow [0, 1509]
      ((lg00CkptLow.slotPair lg00Cert.weight 849).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 1490).1.poly)
      1 [0] = true := by
  decide +kernel

theorem lg00LowPrt_p271_1 :
    realPart lg00Cert.weight lg00Cert.cfgLow [0, 1509]
      ((lg00CkptLow.slotPair lg00Cert.weight 849).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 1490).1.poly)
      1 = some ([], 0) := by
  decide +kernel

theorem lg00LowCv_p271_2 :
    coverOk lg00Cert.cfgLow [0, 1509] 2 [[0]] = true := by
  decide +kernel

theorem lg00LowPg_p271_2_0 :
    groupOk lg00Cert.cfgLow [0, 1509]
      ((lg00CkptLow.slotPair lg00Cert.weight 849).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 1490).1.poly)
      2 [0] = true := by
  decide +kernel

theorem lg00LowPrt_p271_2 :
    realPart lg00Cert.weight lg00Cert.cfgLow [0, 1509]
      ((lg00CkptLow.slotPair lg00Cert.weight 849).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 1490).1.poly)
      2 = some ([], 0) := by
  decide +kernel

theorem lg00LowCv_p271_3 :
    coverOk lg00Cert.cfgLow [0, 1509] 3 [[0]] = true := by
  decide +kernel

theorem lg00LowPg_p271_3_0 :
    groupOk lg00Cert.cfgLow [0, 1509]
      ((lg00CkptLow.slotPair lg00Cert.weight 849).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 1490).1.poly)
      3 [0] = true := by
  decide +kernel

end KAM.LG00Cert
