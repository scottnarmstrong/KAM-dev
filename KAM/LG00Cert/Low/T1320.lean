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
# LG00 Low stage, module 1320 (generated)

Pieces: Gp800_2_0 (group), Rp800_2 (part), Cvp800_3 (decide), Gp800_3_0 (group), Rp800_3 (part).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00LowPg_p800_2_0 :
    groupOk lg00Cert.cfgLow [0, 5094]
      ((lg00CkptLow.slotPair lg00Cert.weight 4559).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 5078).1.poly)
      2 [0] = true := by
  decide +kernel

theorem lg00LowPrt_p800_2 :
    realPart lg00Cert.weight lg00Cert.cfgLow [0, 5094]
      ((lg00CkptLow.slotPair lg00Cert.weight 4559).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 5078).1.poly)
      2 = some ([], 0) := by
  decide +kernel

theorem lg00LowCv_p800_3 :
    coverOk lg00Cert.cfgLow [0, 5094] 3 [[0]] = true := by
  decide +kernel

theorem lg00LowPg_p800_3_0 :
    groupOk lg00Cert.cfgLow [0, 5094]
      ((lg00CkptLow.slotPair lg00Cert.weight 4559).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 5078).1.poly)
      3 [0] = true := by
  decide +kernel

theorem lg00LowPrt_p800_3 :
    realPart lg00Cert.weight lg00Cert.cfgLow [0, 5094]
      ((lg00CkptLow.slotPair lg00Cert.weight 4559).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 5078).1.poly)
      3 = some ([], 0) := by
  decide +kernel

end KAM.LG00Cert
