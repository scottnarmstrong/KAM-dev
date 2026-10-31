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
public import KAM.LG00Cert.Low.T798
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Low stage, module 799 (generated)

Pieces: Cp463_0_3 (chunk), Cp463_0_4 (chunk), Cp463_0_5 (chunk), Hp463_0 (head), Rp463_0 (part),
  Cvp463_1 (decide), Gp463_1_0 (group), Rp463_1 (part), Cvp463_2 (decide).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00LowCk_p463_0_3 :
    chunkOk lg00Cert.cfgLow lg00Cert.weight [0, 2714] 0 87 4500 lg00LowCh_p463_0_3 = true := by
  decide +kernel

theorem lg00LowCk_p463_0_4 :
    chunkOk lg00Cert.cfgLow lg00Cert.weight [0, 2714] 0 87 6000 lg00LowCh_p463_0_4 = true := by
  decide +kernel

theorem lg00LowCk_p463_0_5 :
    chunkOk lg00Cert.cfgLow lg00Cert.weight [0, 2714] 0 87 7500 lg00LowCh_p463_0_5 = true := by
  decide +kernel

theorem lg00LowHd_p463_0 :
    partHeadOk lg00Cert.cfgLow [0, 2714]
      ((lg00CkptLow.slotPair lg00Cert.weight 2593).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 2704).1.poly)
      0 128 87 0 (chunksLen [lg00LowCh_p463_0_0, lg00LowCh_p463_0_1, lg00LowCh_p463_0_2,
        lg00LowCh_p463_0_3, lg00LowCh_p463_0_4, lg00LowCh_p463_0_5]) = true := by
  decide +kernel

theorem lg00LowPrt_p463_0 :
    realPart lg00Cert.weight lg00Cert.cfgLow [0, 2714]
      ((lg00CkptLow.slotPair lg00Cert.weight 2593).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 2704).1.poly)
      0 = some (chunksPart lg00Cert.weight 128 87 [lg00LowCh_p463_0_0, lg00LowCh_p463_0_1,
        lg00LowCh_p463_0_2, lg00LowCh_p463_0_3, lg00LowCh_p463_0_4, lg00LowCh_p463_0_5]) :=
  realPart_of_chunks lg00LowHd_p463_0 (ChunksOk.cons lg00LowCk_p463_0_0 (ChunksOk.cons
    lg00LowCk_p463_0_1 (ChunksOk.cons lg00LowCk_p463_0_2 (ChunksOk.cons lg00LowCk_p463_0_3
    (ChunksOk.cons lg00LowCk_p463_0_4 (ChunksOk.cons lg00LowCk_p463_0_5 ChunksOk.nil))))))

theorem lg00LowCv_p463_1 :
    coverOk lg00Cert.cfgLow [0, 2714] 1 [[0]] = true := by
  decide +kernel

theorem lg00LowPg_p463_1_0 :
    groupOk lg00Cert.cfgLow [0, 2714]
      ((lg00CkptLow.slotPair lg00Cert.weight 2593).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 2704).1.poly)
      1 [0] = true := by
  decide +kernel

theorem lg00LowPrt_p463_1 :
    realPart lg00Cert.weight lg00Cert.cfgLow [0, 2714]
      ((lg00CkptLow.slotPair lg00Cert.weight 2593).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 2704).1.poly)
      1 = some ([], 0) := by
  decide +kernel

theorem lg00LowCv_p463_2 :
    coverOk lg00Cert.cfgLow [0, 2714] 2 [[0]] = true := by
  decide +kernel

end KAM.LG00Cert
