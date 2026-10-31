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
public import KAM.LG00Cert.Low.T794
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Low stage, module 795 (generated)

Pieces: Hp462_2 (head), Rp462_2 (part), Cvp462_3 (decide), Gp462_3_0 (group), Rp462_3 (part).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00LowHd_p462_2 :
    partHeadOk lg00Cert.cfgLow [0, 2713]
      ((lg00CkptLow.slotPair lg00Cert.weight 2588).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 2705).1.poly)
      2 128 63 0 (chunksLen [lg00LowCh_p462_2_0, lg00LowCh_p462_2_1, lg00LowCh_p462_2_2]) = true
    := by
  decide +kernel

theorem lg00LowPrt_p462_2 :
    realPart lg00Cert.weight lg00Cert.cfgLow [0, 2713]
      ((lg00CkptLow.slotPair lg00Cert.weight 2588).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 2705).1.poly)
      2 = some (chunksPart lg00Cert.weight 128 63 [lg00LowCh_p462_2_0, lg00LowCh_p462_2_1,
        lg00LowCh_p462_2_2]) :=
  realPart_of_chunks lg00LowHd_p462_2 (ChunksOk.cons lg00LowCk_p462_2_0 (ChunksOk.cons
    lg00LowCk_p462_2_1 (ChunksOk.cons lg00LowCk_p462_2_2 ChunksOk.nil)))

theorem lg00LowCv_p462_3 :
    coverOk lg00Cert.cfgLow [0, 2713] 3 [[0]] = true := by
  decide +kernel

theorem lg00LowPg_p462_3_0 :
    groupOk lg00Cert.cfgLow [0, 2713]
      ((lg00CkptLow.slotPair lg00Cert.weight 2588).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 2705).1.poly)
      3 [0] = true := by
  decide +kernel

theorem lg00LowPrt_p462_3 :
    realPart lg00Cert.weight lg00Cert.cfgLow [0, 2713]
      ((lg00CkptLow.slotPair lg00Cert.weight 2588).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 2705).1.poly)
      3 = some ([], 0) := by
  decide +kernel

end KAM.LG00Cert
