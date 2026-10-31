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
public import KAM.LG00Cert.Low.T813
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Low stage, module 814 (generated)

Pieces: Cp468_0_3 (chunk), Cp468_0_4 (chunk), Hp468_0 (head), Rp468_0 (part), Cvp468_1 (decide),
  Gp468_1_0 (group), Rp468_1 (part), Cvp468_2 (decide).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00LowCk_p468_0_3 :
    chunkOk lg00Cert.cfgLow lg00Cert.weight [0, 2747] 0 84 4500 lg00LowCh_p468_0_3 = true := by
  decide +kernel

theorem lg00LowCk_p468_0_4 :
    chunkOk lg00Cert.cfgLow lg00Cert.weight [0, 2747] 0 84 6000 lg00LowCh_p468_0_4 = true := by
  decide +kernel

theorem lg00LowHd_p468_0 :
    partHeadOk lg00Cert.cfgLow [0, 2747]
      ((lg00CkptLow.slotPair lg00Cert.weight 2746).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 2746).1.poly)
      0 128 84 0 (chunksLen [lg00LowCh_p468_0_0, lg00LowCh_p468_0_1, lg00LowCh_p468_0_2,
        lg00LowCh_p468_0_3, lg00LowCh_p468_0_4]) = true := by
  decide +kernel

theorem lg00LowPrt_p468_0 :
    realPart lg00Cert.weight lg00Cert.cfgLow [0, 2747]
      ((lg00CkptLow.slotPair lg00Cert.weight 2746).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 2746).1.poly)
      0 = some (chunksPart lg00Cert.weight 128 84 [lg00LowCh_p468_0_0, lg00LowCh_p468_0_1,
        lg00LowCh_p468_0_2, lg00LowCh_p468_0_3, lg00LowCh_p468_0_4]) :=
  realPart_of_chunks lg00LowHd_p468_0 (ChunksOk.cons lg00LowCk_p468_0_0 (ChunksOk.cons
    lg00LowCk_p468_0_1 (ChunksOk.cons lg00LowCk_p468_0_2 (ChunksOk.cons lg00LowCk_p468_0_3
    (ChunksOk.cons lg00LowCk_p468_0_4 ChunksOk.nil)))))

theorem lg00LowCv_p468_1 :
    coverOk lg00Cert.cfgLow [0, 2747] 1 [[0]] = true := by
  decide +kernel

theorem lg00LowPg_p468_1_0 :
    groupOk lg00Cert.cfgLow [0, 2747]
      ((lg00CkptLow.slotPair lg00Cert.weight 2746).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 2746).1.poly)
      1 [0] = true := by
  decide +kernel

theorem lg00LowPrt_p468_1 :
    realPart lg00Cert.weight lg00Cert.cfgLow [0, 2747]
      ((lg00CkptLow.slotPair lg00Cert.weight 2746).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 2746).1.poly)
      1 = some ([], 0) := by
  decide +kernel

theorem lg00LowCv_p468_2 :
    coverOk lg00Cert.cfgLow [0, 2747] 2 [[0]] = true := by
  decide +kernel

end KAM.LG00Cert
