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
public import KAM.LG00Cert.Low.D11
public import KAM.LG00Cert.Low.T748
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Low stage, module 749 (generated)

Pieces: Cp433_0_3 (chunk), Cp433_0_4 (chunk), Hp433_0 (head), Rp433_0 (part), Cvp433_1 (decide),
  Gp433_1_0 (group), Rp433_1 (part), Cvp433_2 (decide), Gp433_2_0 (group).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00LowCk_p433_0_3 :
    chunkOk lg00Cert.cfgLow lg00Cert.weight [0, 2586] 0 78 4500 lg00LowCh_p433_0_3 = true := by
  decide +kernel

theorem lg00LowCk_p433_0_4 :
    chunkOk lg00Cert.cfgLow lg00Cert.weight [0, 2586] 0 78 6000 lg00LowCh_p433_0_4 = true := by
  decide +kernel

theorem lg00LowHd_p433_0 :
    partHeadOk lg00Cert.cfgLow [0, 2586]
      ((lg00CkptLow.slotPair lg00Cert.weight 2581).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 2574).1.poly)
      0 128 78 0 (chunksLen [lg00LowCh_p433_0_0, lg00LowCh_p433_0_1, lg00LowCh_p433_0_2,
        lg00LowCh_p433_0_3, lg00LowCh_p433_0_4]) = true := by
  decide +kernel

theorem lg00LowPrt_p433_0 :
    realPart lg00Cert.weight lg00Cert.cfgLow [0, 2586]
      ((lg00CkptLow.slotPair lg00Cert.weight 2581).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 2574).1.poly)
      0 = some (chunksPart lg00Cert.weight 128 78 [lg00LowCh_p433_0_0, lg00LowCh_p433_0_1,
        lg00LowCh_p433_0_2, lg00LowCh_p433_0_3, lg00LowCh_p433_0_4]) :=
  realPart_of_chunks lg00LowHd_p433_0 (ChunksOk.cons lg00LowCk_p433_0_0 (ChunksOk.cons
    lg00LowCk_p433_0_1 (ChunksOk.cons lg00LowCk_p433_0_2 (ChunksOk.cons lg00LowCk_p433_0_3
    (ChunksOk.cons lg00LowCk_p433_0_4 ChunksOk.nil)))))

theorem lg00LowCv_p433_1 :
    coverOk lg00Cert.cfgLow [0, 2586] 1 [[0]] = true := by
  decide +kernel

theorem lg00LowPg_p433_1_0 :
    groupOk lg00Cert.cfgLow [0, 2586]
      ((lg00CkptLow.slotPair lg00Cert.weight 2581).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 2574).1.poly)
      1 [0] = true := by
  decide +kernel

theorem lg00LowPrt_p433_1 :
    realPart lg00Cert.weight lg00Cert.cfgLow [0, 2586]
      ((lg00CkptLow.slotPair lg00Cert.weight 2581).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 2574).1.poly)
      1 = some ([], 0) := by
  decide +kernel

theorem lg00LowCv_p433_2 :
    coverOk lg00Cert.cfgLow [0, 2586] 2 [[0]] = true := by
  decide +kernel

theorem lg00LowPg_p433_2_0 :
    groupOk lg00Cert.cfgLow [0, 2586]
      ((lg00CkptLow.slotPair lg00Cert.weight 2581).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 2574).1.poly)
      2 [0] = true := by
  decide +kernel

end KAM.LG00Cert
