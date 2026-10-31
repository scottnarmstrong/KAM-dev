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
public import KAM.LG00Cert.Low.T817
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Low stage, module 818 (generated)

Pieces: Cp469_0_2 (chunk), Cp469_0_3 (chunk), Hp469_0 (head), Rp469_0 (part), Cvp469_1 (decide),
  Gp469_1_0 (group), Rp469_1 (part), Cvp469_2 (decide), Gp469_2_0 (group).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00LowCk_p469_0_2 :
    chunkOk lg00Cert.cfgLow lg00Cert.weight [0, 2748] 0 68 3000 lg00LowCh_p469_0_2 = true := by
  decide +kernel

theorem lg00LowCk_p469_0_3 :
    chunkOk lg00Cert.cfgLow lg00Cert.weight [0, 2748] 0 68 4500 lg00LowCh_p469_0_3 = true := by
  decide +kernel

theorem lg00LowHd_p469_0 :
    partHeadOk lg00Cert.cfgLow [0, 2748]
      ((lg00CkptLow.slotPair lg00Cert.weight 2746).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 2747).1.poly)
      0 128 68 0 (chunksLen [lg00LowCh_p469_0_0, lg00LowCh_p469_0_1, lg00LowCh_p469_0_2,
        lg00LowCh_p469_0_3]) = true := by
  decide +kernel

theorem lg00LowPrt_p469_0 :
    realPart lg00Cert.weight lg00Cert.cfgLow [0, 2748]
      ((lg00CkptLow.slotPair lg00Cert.weight 2746).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 2747).1.poly)
      0 = some (chunksPart lg00Cert.weight 128 68 [lg00LowCh_p469_0_0, lg00LowCh_p469_0_1,
        lg00LowCh_p469_0_2, lg00LowCh_p469_0_3]) :=
  realPart_of_chunks lg00LowHd_p469_0 (ChunksOk.cons lg00LowCk_p469_0_0 (ChunksOk.cons
    lg00LowCk_p469_0_1 (ChunksOk.cons lg00LowCk_p469_0_2 (ChunksOk.cons lg00LowCk_p469_0_3
    ChunksOk.nil))))

theorem lg00LowCv_p469_1 :
    coverOk lg00Cert.cfgLow [0, 2748] 1 [[0]] = true := by
  decide +kernel

theorem lg00LowPg_p469_1_0 :
    groupOk lg00Cert.cfgLow [0, 2748]
      ((lg00CkptLow.slotPair lg00Cert.weight 2746).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 2747).1.poly)
      1 [0] = true := by
  decide +kernel

theorem lg00LowPrt_p469_1 :
    realPart lg00Cert.weight lg00Cert.cfgLow [0, 2748]
      ((lg00CkptLow.slotPair lg00Cert.weight 2746).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 2747).1.poly)
      1 = some ([], 0) := by
  decide +kernel

theorem lg00LowCv_p469_2 :
    coverOk lg00Cert.cfgLow [0, 2748] 2 [[0]] = true := by
  decide +kernel

theorem lg00LowPg_p469_2_0 :
    groupOk lg00Cert.cfgLow [0, 2748]
      ((lg00CkptLow.slotPair lg00Cert.weight 2746).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 2747).1.poly)
      2 [0] = true := by
  decide +kernel

end KAM.LG00Cert
