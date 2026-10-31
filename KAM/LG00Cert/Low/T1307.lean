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
# LG00 Low stage, module 1307 (generated)

Pieces: Rp797_0 (part), Cvp797_1 (decide), Gp797_1_0 (group), Rp797_1 (part), Cvp797_2 (decide),
  Gp797_2_0 (group).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00LowPrt_p797_0 :
    realPart lg00Cert.weight lg00Cert.cfgLow [0, 5091]
      ((lg00CkptLow.slotPair lg00Cert.weight 4559).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 5076).1.poly)
      0 = some ([], 0) := by
  decide +kernel

theorem lg00LowCv_p797_1 :
    coverOk lg00Cert.cfgLow [0, 5091] 1 [[0]] = true := by
  decide +kernel

theorem lg00LowPg_p797_1_0 :
    groupOk lg00Cert.cfgLow [0, 5091]
      ((lg00CkptLow.slotPair lg00Cert.weight 4559).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 5076).1.poly)
      1 [0] = true := by
  decide +kernel

theorem lg00LowPrt_p797_1 :
    realPart lg00Cert.weight lg00Cert.cfgLow [0, 5091]
      ((lg00CkptLow.slotPair lg00Cert.weight 4559).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 5076).1.poly)
      1 = some ([], 0) := by
  decide +kernel

theorem lg00LowCv_p797_2 :
    coverOk lg00Cert.cfgLow [0, 5091] 2 [[0], [1], [2]] = true := by
  decide +kernel

theorem lg00LowPg_p797_2_0 :
    groupOk lg00Cert.cfgLow [0, 5091]
      ((lg00CkptLow.slotPair lg00Cert.weight 4559).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 5076).1.poly)
      2 [0] = true := by
  decide +kernel

end KAM.LG00Cert
