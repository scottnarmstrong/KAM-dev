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
# LG00 Low stage, module 1020 (generated)

Pieces: Gp592_0_0 (group), Rp592_0 (part), Cvp592_1 (decide), Gp592_1_0 (group), Rp592_1 (part),
  Cvp592_2 (decide), Gp592_2_0 (group).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00LowPg_p592_0_0 :
    groupOk lg00Cert.cfgLow [0, 3619]
      ((lg00CkptLow.slotPair lg00Cert.weight 3087).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 3604).1.poly)
      0 [0] = true := by
  decide +kernel

theorem lg00LowPrt_p592_0 :
    realPart lg00Cert.weight lg00Cert.cfgLow [0, 3619]
      ((lg00CkptLow.slotPair lg00Cert.weight 3087).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 3604).1.poly)
      0 = some ([], 0) := by
  decide +kernel

theorem lg00LowCv_p592_1 :
    coverOk lg00Cert.cfgLow [0, 3619] 1 [[0]] = true := by
  decide +kernel

theorem lg00LowPg_p592_1_0 :
    groupOk lg00Cert.cfgLow [0, 3619]
      ((lg00CkptLow.slotPair lg00Cert.weight 3087).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 3604).1.poly)
      1 [0] = true := by
  decide +kernel

theorem lg00LowPrt_p592_1 :
    realPart lg00Cert.weight lg00Cert.cfgLow [0, 3619]
      ((lg00CkptLow.slotPair lg00Cert.weight 3087).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 3604).1.poly)
      1 = some ([], 0) := by
  decide +kernel

theorem lg00LowCv_p592_2 :
    coverOk lg00Cert.cfgLow [0, 3619] 2 [[0], [1], [2]] = true := by
  decide +kernel

theorem lg00LowPg_p592_2_0 :
    groupOk lg00Cert.cfgLow [0, 3619]
      ((lg00CkptLow.slotPair lg00Cert.weight 3087).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 3604).1.poly)
      2 [0] = true := by
  decide +kernel

end KAM.LG00Cert
