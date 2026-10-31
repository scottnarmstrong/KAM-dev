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
# LG00 Low stage, module 66 (generated)

Pieces: Rp36_0 (part), Cvp36_1 (decide), Gp36_1_0 (group), Rp36_1 (part), Cvp36_2 (decide),
  Gp36_2_0 (group).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00LowPrt_p36_0 :
    realPart lg00Cert.weight lg00Cert.cfgLow [0, 149]
      ((lg00CkptLow.slotPair lg00Cert.weight 69).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 142).1.poly)
      0 = some ([], 0) := by
  decide +kernel

theorem lg00LowCv_p36_1 :
    coverOk lg00Cert.cfgLow [0, 149] 1 [[0]] = true := by
  decide +kernel

theorem lg00LowPg_p36_1_0 :
    groupOk lg00Cert.cfgLow [0, 149]
      ((lg00CkptLow.slotPair lg00Cert.weight 69).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 142).1.poly)
      1 [0] = true := by
  decide +kernel

theorem lg00LowPrt_p36_1 :
    realPart lg00Cert.weight lg00Cert.cfgLow [0, 149]
      ((lg00CkptLow.slotPair lg00Cert.weight 69).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 142).1.poly)
      1 = some ([], 0) := by
  decide +kernel

theorem lg00LowCv_p36_2 :
    coverOk lg00Cert.cfgLow [0, 149] 2 [[0], [1], [2]] = true := by
  decide +kernel

theorem lg00LowPg_p36_2_0 :
    groupOk lg00Cert.cfgLow [0, 149]
      ((lg00CkptLow.slotPair lg00Cert.weight 69).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 142).1.poly)
      2 [0] = true := by
  decide +kernel

end KAM.LG00Cert
