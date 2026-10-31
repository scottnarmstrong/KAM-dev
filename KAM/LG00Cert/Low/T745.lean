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
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Low stage, module 745 (generated)

Pieces: Gp432_1_0 (group), Rp432_1 (part), Cvp432_2 (decide), Gp432_2_0 (group), Rp432_2 (part),
  Cvp432_3 (decide), Gp432_3_0 (group), Rp432_3 (part).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00LowPg_p432_1_0 :
    groupOk lg00Cert.cfgLow [0, 2585]
      ((lg00CkptLow.slotPair lg00Cert.weight 2578).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 2574).1.poly)
      1 [0] = true := by
  decide +kernel

theorem lg00LowPrt_p432_1 :
    realPart lg00Cert.weight lg00Cert.cfgLow [0, 2585]
      ((lg00CkptLow.slotPair lg00Cert.weight 2578).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 2574).1.poly)
      1 = some ([], 0) := by
  decide +kernel

theorem lg00LowCv_p432_2 :
    coverOk lg00Cert.cfgLow [0, 2585] 2 [[0]] = true := by
  decide +kernel

theorem lg00LowPg_p432_2_0 :
    groupOk lg00Cert.cfgLow [0, 2585]
      ((lg00CkptLow.slotPair lg00Cert.weight 2578).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 2574).1.poly)
      2 [0] = true := by
  decide +kernel

theorem lg00LowPrt_p432_2 :
    realPart lg00Cert.weight lg00Cert.cfgLow [0, 2585]
      ((lg00CkptLow.slotPair lg00Cert.weight 2578).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 2574).1.poly)
      2 = some ([], 0) := by
  decide +kernel

theorem lg00LowCv_p432_3 :
    coverOk lg00Cert.cfgLow [0, 2585] 3 [[0]] = true := by
  decide +kernel

theorem lg00LowPg_p432_3_0 :
    groupOk lg00Cert.cfgLow [0, 2585]
      ((lg00CkptLow.slotPair lg00Cert.weight 2578).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 2574).1.poly)
      3 [0] = true := by
  decide +kernel

theorem lg00LowPrt_p432_3 :
    realPart lg00Cert.weight lg00Cert.cfgLow [0, 2585]
      ((lg00CkptLow.slotPair lg00Cert.weight 2578).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 2574).1.poly)
      3 = some ([], 0) := by
  decide +kernel

end KAM.LG00Cert
