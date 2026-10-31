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
public import KAM.LG00Cert.Low.T843
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Low stage, module 844 (generated)

Pieces: Cp478_0_3 (chunk), Cp478_0_4 (chunk), Cp478_0_5 (chunk), Hp478_0 (head), Rp478_0 (part),
  Cvp478_1 (decide), Gp478_1_0 (group).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00LowCk_p478_0_3 :
    chunkOk lg00Cert.cfgLow lg00Cert.weight [0, 2792] 0 92 4500 lg00LowCh_p478_0_3 = true := by
  decide +kernel

theorem lg00LowCk_p478_0_4 :
    chunkOk lg00Cert.cfgLow lg00Cert.weight [0, 2792] 0 92 6000 lg00LowCh_p478_0_4 = true := by
  decide +kernel

theorem lg00LowCk_p478_0_5 :
    chunkOk lg00Cert.cfgLow lg00Cert.weight [0, 2792] 0 92 7500 lg00LowCh_p478_0_5 = true := by
  decide +kernel

theorem lg00LowHd_p478_0 :
    partHeadOk lg00Cert.cfgLow [0, 2792]
      ((lg00CkptLow.slotPair lg00Cert.weight 2745).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 2772).1.poly)
      0 128 92 0 (chunksLen [lg00LowCh_p478_0_0, lg00LowCh_p478_0_1, lg00LowCh_p478_0_2,
        lg00LowCh_p478_0_3, lg00LowCh_p478_0_4, lg00LowCh_p478_0_5]) = true := by
  decide +kernel

theorem lg00LowPrt_p478_0 :
    realPart lg00Cert.weight lg00Cert.cfgLow [0, 2792]
      ((lg00CkptLow.slotPair lg00Cert.weight 2745).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 2772).1.poly)
      0 = some (chunksPart lg00Cert.weight 128 92 [lg00LowCh_p478_0_0, lg00LowCh_p478_0_1,
        lg00LowCh_p478_0_2, lg00LowCh_p478_0_3, lg00LowCh_p478_0_4, lg00LowCh_p478_0_5]) :=
  realPart_of_chunks lg00LowHd_p478_0 (ChunksOk.cons lg00LowCk_p478_0_0 (ChunksOk.cons
    lg00LowCk_p478_0_1 (ChunksOk.cons lg00LowCk_p478_0_2 (ChunksOk.cons lg00LowCk_p478_0_3
    (ChunksOk.cons lg00LowCk_p478_0_4 (ChunksOk.cons lg00LowCk_p478_0_5 ChunksOk.nil))))))

theorem lg00LowCv_p478_1 :
    coverOk lg00Cert.cfgLow [0, 2792] 1 [[0]] = true := by
  decide +kernel

theorem lg00LowPg_p478_1_0 :
    groupOk lg00Cert.cfgLow [0, 2792]
      ((lg00CkptLow.slotPair lg00Cert.weight 2745).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 2772).1.poly)
      1 [0] = true := by
  decide +kernel

end KAM.LG00Cert
