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
# LG00 Low stage, module 528 (generated)

Pieces: Gp303_2_0 (group), Rp303_2 (part), Cvp303_3 (decide), Gp303_3_0 (group), Rp303_3 (part).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00LowPg_p303_2_0 :
    groupOk lg00Cert.cfgLow [0, 1731]
      ((lg00CkptLow.slotPair lg00Cert.weight 1653).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 1725).1.poly)
      2 [0] = true := by
  decide +kernel

theorem lg00LowPrt_p303_2 :
    realPart lg00Cert.weight lg00Cert.cfgLow [0, 1731]
      ((lg00CkptLow.slotPair lg00Cert.weight 1653).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 1725).1.poly)
      2 = some ([], 0) := by
  decide +kernel

theorem lg00LowCv_p303_3 :
    coverOk lg00Cert.cfgLow [0, 1731] 3 [[0]] = true := by
  decide +kernel

theorem lg00LowPg_p303_3_0 :
    groupOk lg00Cert.cfgLow [0, 1731]
      ((lg00CkptLow.slotPair lg00Cert.weight 1653).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 1725).1.poly)
      3 [0] = true := by
  decide +kernel

theorem lg00LowPrt_p303_3 :
    realPart lg00Cert.weight lg00Cert.cfgLow [0, 1731]
      ((lg00CkptLow.slotPair lg00Cert.weight 1653).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 1725).1.poly)
      3 = some ([], 0) := by
  decide +kernel

end KAM.LG00Cert
