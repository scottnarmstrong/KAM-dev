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
# LG00 Low stage, module 778 (generated)

Pieces: Gp458_1_0 (group), Rp458_1 (part), Cvp458_2 (decide), Gp458_2_0 (group), Gp458_2_1 (group).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00LowPg_p458_1_0 :
    groupOk lg00Cert.cfgLow [0, 2709]
      ((lg00CkptLow.slotPair lg00Cert.weight 2585).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 2705).1.poly)
      1 [0] = true := by
  decide +kernel

theorem lg00LowPrt_p458_1 :
    realPart lg00Cert.weight lg00Cert.cfgLow [0, 2709]
      ((lg00CkptLow.slotPair lg00Cert.weight 2585).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 2705).1.poly)
      1 = some ([], 0) := by
  decide +kernel

theorem lg00LowCv_p458_2 :
    coverOk lg00Cert.cfgLow [0, 2709] 2 [[0], [1]] = true := by
  decide +kernel

theorem lg00LowPg_p458_2_0 :
    groupOk lg00Cert.cfgLow [0, 2709]
      ((lg00CkptLow.slotPair lg00Cert.weight 2585).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 2705).1.poly)
      2 [0] = true := by
  decide +kernel

theorem lg00LowPg_p458_2_1 :
    groupOk lg00Cert.cfgLow [0, 2709]
      ((lg00CkptLow.slotPair lg00Cert.weight 2585).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 2705).1.poly)
      2 [1] = true := by
  decide +kernel

end KAM.LG00Cert
