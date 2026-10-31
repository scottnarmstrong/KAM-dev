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
public import KAM.LG00Cert.Low.D17
public import KAM.LG00Cert.Low.T1169
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Low stage, module 1170 (generated)

Pieces: Hp711_2 (head), Rp711_2 (part), Cvp711_3 (decide), Gp711_3_0 (group), Rp711_3 (part).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00LowHd_p711_2 :
    partHeadOk lg00Cert.cfgLow [0, 4483]
      ((lg00CkptLow.slotPair lg00Cert.weight 3674).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 4468).1.poly)
      2 128 63 0 (chunksLen [lg00LowCh_p711_2_0, lg00LowCh_p711_2_1, lg00LowCh_p711_2_2]) = true
    := by
  decide +kernel

theorem lg00LowPrt_p711_2 :
    realPart lg00Cert.weight lg00Cert.cfgLow [0, 4483]
      ((lg00CkptLow.slotPair lg00Cert.weight 3674).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 4468).1.poly)
      2 = some (chunksPart lg00Cert.weight 128 63 [lg00LowCh_p711_2_0, lg00LowCh_p711_2_1,
        lg00LowCh_p711_2_2]) :=
  realPart_of_chunks lg00LowHd_p711_2 (ChunksOk.cons lg00LowCk_p711_2_0 (ChunksOk.cons
    lg00LowCk_p711_2_1 (ChunksOk.cons lg00LowCk_p711_2_2 ChunksOk.nil)))

theorem lg00LowCv_p711_3 :
    coverOk lg00Cert.cfgLow [0, 4483] 3 [[0]] = true := by
  decide +kernel

theorem lg00LowPg_p711_3_0 :
    groupOk lg00Cert.cfgLow [0, 4483]
      ((lg00CkptLow.slotPair lg00Cert.weight 3674).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 4468).1.poly)
      3 [0] = true := by
  decide +kernel

theorem lg00LowPrt_p711_3 :
    realPart lg00Cert.weight lg00Cert.cfgLow [0, 4483]
      ((lg00CkptLow.slotPair lg00Cert.weight 3674).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 4468).1.poly)
      3 = some ([], 0) := by
  decide +kernel

end KAM.LG00Cert
