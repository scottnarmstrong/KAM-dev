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
# LG00 Low stage, module 1300 (generated)

Pieces: Gp795_2_0 (group), Rp795_2 (part), Cvp795_3 (decide), Gp795_3_0 (group), Rp795_3 (part).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00LowPg_p795_2_0 :
    groupOk lg00Cert.cfgLow [0, 5089]
      ((lg00CkptLow.slotPair lg00Cert.weight 4559).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 5074).1.poly)
      2 [0] = true := by
  decide +kernel

theorem lg00LowPrt_p795_2 :
    realPart lg00Cert.weight lg00Cert.cfgLow [0, 5089]
      ((lg00CkptLow.slotPair lg00Cert.weight 4559).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 5074).1.poly)
      2 = some ([], 0) := by
  decide +kernel

theorem lg00LowCv_p795_3 :
    coverOk lg00Cert.cfgLow [0, 5089] 3 [[0]] = true := by
  decide +kernel

theorem lg00LowPg_p795_3_0 :
    groupOk lg00Cert.cfgLow [0, 5089]
      ((lg00CkptLow.slotPair lg00Cert.weight 4559).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 5074).1.poly)
      3 [0] = true := by
  decide +kernel

theorem lg00LowPrt_p795_3 :
    realPart lg00Cert.weight lg00Cert.cfgLow [0, 5089]
      ((lg00CkptLow.slotPair lg00Cert.weight 4559).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 5074).1.poly)
      3 = some ([], 0) := by
  decide +kernel

end KAM.LG00Cert
