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
public import KAM.LG00Cert.Low.D2
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Low stage, module 121 (generated)

Pieces: Rp70_1 (part), Cvp70_2 (decide), Gp70_2_0 (group), Gp70_2_1 (group), Cp70_2_0 (chunk).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00LowPrt_p70_1 :
    realPart lg00Cert.weight lg00Cert.cfgLow [0, 310]
      ((lg00CkptLow.slotPair lg00Cert.weight 186).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 306).1.poly)
      1 = some ([], 0) := by
  decide +kernel

theorem lg00LowCv_p70_2 :
    coverOk lg00Cert.cfgLow [0, 310] 2 [[0], [1]] = true := by
  decide +kernel

theorem lg00LowPg_p70_2_0 :
    groupOk lg00Cert.cfgLow [0, 310]
      ((lg00CkptLow.slotPair lg00Cert.weight 186).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 306).1.poly)
      2 [0] = true := by
  decide +kernel

theorem lg00LowPg_p70_2_1 :
    groupOk lg00Cert.cfgLow [0, 310]
      ((lg00CkptLow.slotPair lg00Cert.weight 186).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 306).1.poly)
      2 [1] = true := by
  decide +kernel

theorem lg00LowCk_p70_2_0 :
    chunkOk lg00Cert.cfgLow lg00Cert.weight [0, 310] 2 54 0 lg00LowCh_p70_2_0 = true := by
  decide +kernel

end KAM.LG00Cert
