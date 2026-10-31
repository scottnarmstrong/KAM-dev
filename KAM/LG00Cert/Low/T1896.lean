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
# LG00 Low stage, module 1896 (generated)

Pieces: Gp1153_2_0 (group), Rp1153_2 (part), Cvp1153_3 (decide), Gp1153_3_0 (group), Rp1153_3
  (part).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00LowPg_p1153_2_0 :
    groupOk lg00Cert.cfgLow [0, 7291]
      ((lg00CkptLow.slotPair lg00Cert.weight 2807).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 4494).1.poly)
      2 [0] = true := by
  decide +kernel

theorem lg00LowPrt_p1153_2 :
    realPart lg00Cert.weight lg00Cert.cfgLow [0, 7291]
      ((lg00CkptLow.slotPair lg00Cert.weight 2807).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 4494).1.poly)
      2 = some ([], 0) := by
  decide +kernel

theorem lg00LowCv_p1153_3 :
    coverOk lg00Cert.cfgLow [0, 7291] 3 [[0]] = true := by
  decide +kernel

theorem lg00LowPg_p1153_3_0 :
    groupOk lg00Cert.cfgLow [0, 7291]
      ((lg00CkptLow.slotPair lg00Cert.weight 2807).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 4494).1.poly)
      3 [0] = true := by
  decide +kernel

theorem lg00LowPrt_p1153_3 :
    realPart lg00Cert.weight lg00Cert.cfgLow [0, 7291]
      ((lg00CkptLow.slotPair lg00Cert.weight 2807).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 4494).1.poly)
      3 = some ([], 0) := by
  decide +kernel

end KAM.LG00Cert
