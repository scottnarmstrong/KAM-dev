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
public import KAM.LG00Cert.Low.D12
public import KAM.LG00Cert.Low.T785
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Low stage, module 786 (generated)

Pieces: Cp460_0_2 (chunk), Hp460_0 (head), Rp460_0 (part), Cvp460_1 (decide), Gp460_1_0 (group),
  Rp460_1 (part), Cvp460_2 (decide), Gp460_2_0 (group), Rp460_2 (part), Cvp460_3 (decide).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00LowCk_p460_0_2 :
    chunkOk lg00Cert.cfgLow lg00Cert.weight [0, 2711] 0 58 3000 lg00LowCh_p460_0_2 = true := by
  decide +kernel

theorem lg00LowHd_p460_0 :
    partHeadOk lg00Cert.cfgLow [0, 2711]
      ((lg00CkptLow.slotPair lg00Cert.weight 2585).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 2706).1.poly)
      0 128 58 0 (chunksLen [lg00LowCh_p460_0_0, lg00LowCh_p460_0_1, lg00LowCh_p460_0_2]) = true
    := by
  decide +kernel

theorem lg00LowPrt_p460_0 :
    realPart lg00Cert.weight lg00Cert.cfgLow [0, 2711]
      ((lg00CkptLow.slotPair lg00Cert.weight 2585).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 2706).1.poly)
      0 = some (chunksPart lg00Cert.weight 128 58 [lg00LowCh_p460_0_0, lg00LowCh_p460_0_1,
        lg00LowCh_p460_0_2]) :=
  realPart_of_chunks lg00LowHd_p460_0 (ChunksOk.cons lg00LowCk_p460_0_0 (ChunksOk.cons
    lg00LowCk_p460_0_1 (ChunksOk.cons lg00LowCk_p460_0_2 ChunksOk.nil)))

theorem lg00LowCv_p460_1 :
    coverOk lg00Cert.cfgLow [0, 2711] 1 [[0]] = true := by
  decide +kernel

theorem lg00LowPg_p460_1_0 :
    groupOk lg00Cert.cfgLow [0, 2711]
      ((lg00CkptLow.slotPair lg00Cert.weight 2585).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 2706).1.poly)
      1 [0] = true := by
  decide +kernel

theorem lg00LowPrt_p460_1 :
    realPart lg00Cert.weight lg00Cert.cfgLow [0, 2711]
      ((lg00CkptLow.slotPair lg00Cert.weight 2585).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 2706).1.poly)
      1 = some ([], 0) := by
  decide +kernel

theorem lg00LowCv_p460_2 :
    coverOk lg00Cert.cfgLow [0, 2711] 2 [[0]] = true := by
  decide +kernel

theorem lg00LowPg_p460_2_0 :
    groupOk lg00Cert.cfgLow [0, 2711]
      ((lg00CkptLow.slotPair lg00Cert.weight 2585).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 2706).1.poly)
      2 [0] = true := by
  decide +kernel

theorem lg00LowPrt_p460_2 :
    realPart lg00Cert.weight lg00Cert.cfgLow [0, 2711]
      ((lg00CkptLow.slotPair lg00Cert.weight 2585).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 2706).1.poly)
      2 = some ([], 0) := by
  decide +kernel

theorem lg00LowCv_p460_3 :
    coverOk lg00Cert.cfgLow [0, 2711] 3 [[0]] = true := by
  decide +kernel

end KAM.LG00Cert
