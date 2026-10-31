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
# LG00 Low stage, module 1748 (generated)

Pieces: Gp1100_2_0 (group), Rp1100_2 (part), Cvp1100_3 (decide), Gp1100_3_0 (group), Rp1100_3
  (part).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00LowPg_p1100_2_0 :
    groupOk lg00Cert.cfgLow [0, 7235]
      ((lg00CkptLow.slotPair lg00Cert.weight 2809).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 7197).1.poly)
      2 [0] = true := by
  decide +kernel

theorem lg00LowPrt_p1100_2 :
    realPart lg00Cert.weight lg00Cert.cfgLow [0, 7235]
      ((lg00CkptLow.slotPair lg00Cert.weight 2809).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 7197).1.poly)
      2 = some ([], 0) := by
  decide +kernel

theorem lg00LowCv_p1100_3 :
    coverOk lg00Cert.cfgLow [0, 7235] 3 [[0]] = true := by
  decide +kernel

theorem lg00LowPg_p1100_3_0 :
    groupOk lg00Cert.cfgLow [0, 7235]
      ((lg00CkptLow.slotPair lg00Cert.weight 2809).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 7197).1.poly)
      3 [0] = true := by
  decide +kernel

theorem lg00LowPrt_p1100_3 :
    realPart lg00Cert.weight lg00Cert.cfgLow [0, 7235]
      ((lg00CkptLow.slotPair lg00Cert.weight 2809).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 7197).1.poly)
      3 = some ([], 0) := by
  decide +kernel

end KAM.LG00Cert
