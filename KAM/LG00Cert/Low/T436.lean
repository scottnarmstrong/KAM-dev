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
public import KAM.LG00Cert.Low.T435
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Low stage, module 436 (generated)

Pieces: Cp267_0_2 (chunk), Hp267_0 (head), Rp267_0 (part), Cvp267_1 (decide), Gp267_1_0 (group),
  Rp267_1 (part), Cvp267_2 (decide), Gp267_2_0 (group), Rp267_2 (part), Cvp267_3 (decide),
  Gp267_3_0 (group).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00LowCk_p267_0_2 :
    chunkOk lg00Cert.cfgLow lg00Cert.weight [0, 1505] 0 57 3000 lg00LowCh_p267_0_2 = true := by
  decide +kernel

theorem lg00LowHd_p267_0 :
    partHeadOk lg00Cert.cfgLow [0, 1505]
      ((lg00CkptLow.slotPair lg00Cert.weight 849).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 1488).1.poly)
      0 128 57 0 (chunksLen [lg00LowCh_p267_0_0, lg00LowCh_p267_0_1, lg00LowCh_p267_0_2]) = true
    := by
  decide +kernel

theorem lg00LowPrt_p267_0 :
    realPart lg00Cert.weight lg00Cert.cfgLow [0, 1505]
      ((lg00CkptLow.slotPair lg00Cert.weight 849).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 1488).1.poly)
      0 = some (chunksPart lg00Cert.weight 128 57 [lg00LowCh_p267_0_0, lg00LowCh_p267_0_1,
        lg00LowCh_p267_0_2]) :=
  realPart_of_chunks lg00LowHd_p267_0 (ChunksOk.cons lg00LowCk_p267_0_0 (ChunksOk.cons
    lg00LowCk_p267_0_1 (ChunksOk.cons lg00LowCk_p267_0_2 ChunksOk.nil)))

theorem lg00LowCv_p267_1 :
    coverOk lg00Cert.cfgLow [0, 1505] 1 [[0]] = true := by
  decide +kernel

theorem lg00LowPg_p267_1_0 :
    groupOk lg00Cert.cfgLow [0, 1505]
      ((lg00CkptLow.slotPair lg00Cert.weight 849).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 1488).1.poly)
      1 [0] = true := by
  decide +kernel

theorem lg00LowPrt_p267_1 :
    realPart lg00Cert.weight lg00Cert.cfgLow [0, 1505]
      ((lg00CkptLow.slotPair lg00Cert.weight 849).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 1488).1.poly)
      1 = some ([], 0) := by
  decide +kernel

theorem lg00LowCv_p267_2 :
    coverOk lg00Cert.cfgLow [0, 1505] 2 [[0]] = true := by
  decide +kernel

theorem lg00LowPg_p267_2_0 :
    groupOk lg00Cert.cfgLow [0, 1505]
      ((lg00CkptLow.slotPair lg00Cert.weight 849).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 1488).1.poly)
      2 [0] = true := by
  decide +kernel

theorem lg00LowPrt_p267_2 :
    realPart lg00Cert.weight lg00Cert.cfgLow [0, 1505]
      ((lg00CkptLow.slotPair lg00Cert.weight 849).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 1488).1.poly)
      2 = some ([], 0) := by
  decide +kernel

theorem lg00LowCv_p267_3 :
    coverOk lg00Cert.cfgLow [0, 1505] 3 [[0]] = true := by
  decide +kernel

theorem lg00LowPg_p267_3_0 :
    groupOk lg00Cert.cfgLow [0, 1505]
      ((lg00CkptLow.slotPair lg00Cert.weight 849).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 1488).1.poly)
      3 [0] = true := by
  decide +kernel

end KAM.LG00Cert
