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
# LG00 Low stage, module 850 (generated)

Pieces: Rp479_1 (part), Cvp479_2 (decide), Gp479_2_0 (group), Rp479_2 (part), Cvp479_3 (decide),
  Gp479_3_0 (group), Rp479_3 (part).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00LowPrt_p479_1 :
    realPart lg00Cert.weight lg00Cert.cfgLow [0, 2793]
      ((lg00CkptLow.slotPair lg00Cert.weight 2752).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 2772).1.poly)
      1 = some ([], 0) := by
  decide +kernel

theorem lg00LowCv_p479_2 :
    coverOk lg00Cert.cfgLow [0, 2793] 2 [[0]] = true := by
  decide +kernel

theorem lg00LowPg_p479_2_0 :
    groupOk lg00Cert.cfgLow [0, 2793]
      ((lg00CkptLow.slotPair lg00Cert.weight 2752).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 2772).1.poly)
      2 [0] = true := by
  decide +kernel

theorem lg00LowPrt_p479_2 :
    realPart lg00Cert.weight lg00Cert.cfgLow [0, 2793]
      ((lg00CkptLow.slotPair lg00Cert.weight 2752).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 2772).1.poly)
      2 = some ([], 0) := by
  decide +kernel

theorem lg00LowCv_p479_3 :
    coverOk lg00Cert.cfgLow [0, 2793] 3 [[0]] = true := by
  decide +kernel

theorem lg00LowPg_p479_3_0 :
    groupOk lg00Cert.cfgLow [0, 2793]
      ((lg00CkptLow.slotPair lg00Cert.weight 2752).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 2772).1.poly)
      3 [0] = true := by
  decide +kernel

theorem lg00LowPrt_p479_3 :
    realPart lg00Cert.weight lg00Cert.cfgLow [0, 2793]
      ((lg00CkptLow.slotPair lg00Cert.weight 2752).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 2772).1.poly)
      3 = some ([], 0) := by
  decide +kernel

end KAM.LG00Cert
