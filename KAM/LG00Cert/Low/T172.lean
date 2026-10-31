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
# LG00 Low stage, module 172 (generated)

Pieces: Gp92_2_0 (group), Rp92_2 (part), Cvp92_3 (decide), Gp92_3_0 (group), Rp92_3 (part).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00LowPg_p92_2_0 :
    groupOk lg00Cert.cfgLow [0, 405]
      ((lg00CkptLow.slotPair lg00Cert.weight 397).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 404).1.poly)
      2 [0] = true := by
  decide +kernel

theorem lg00LowPrt_p92_2 :
    realPart lg00Cert.weight lg00Cert.cfgLow [0, 405]
      ((lg00CkptLow.slotPair lg00Cert.weight 397).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 404).1.poly)
      2 = some ([], 0) := by
  decide +kernel

theorem lg00LowCv_p92_3 :
    coverOk lg00Cert.cfgLow [0, 405] 3 [[0]] = true := by
  decide +kernel

theorem lg00LowPg_p92_3_0 :
    groupOk lg00Cert.cfgLow [0, 405]
      ((lg00CkptLow.slotPair lg00Cert.weight 397).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 404).1.poly)
      3 [0] = true := by
  decide +kernel

theorem lg00LowPrt_p92_3 :
    realPart lg00Cert.weight lg00Cert.cfgLow [0, 405]
      ((lg00CkptLow.slotPair lg00Cert.weight 397).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 404).1.poly)
      3 = some ([], 0) := by
  decide +kernel

end KAM.LG00Cert
