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
# LG00 Low stage, module 557 (generated)

Pieces: Rp314_2 (part), Cvp314_3 (decide), Gp314_3_0 (group), Rp314_3 (part).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00LowPrt_p314_2 :
    realPart lg00Cert.weight lg00Cert.cfgLow [0, 1778]
      ((lg00CkptLow.slotPair lg00Cert.weight 1766).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 1776).1.poly)
      2 = some ([], 0) := by
  decide +kernel

theorem lg00LowCv_p314_3 :
    coverOk lg00Cert.cfgLow [0, 1778] 3 [[0]] = true := by
  decide +kernel

theorem lg00LowPg_p314_3_0 :
    groupOk lg00Cert.cfgLow [0, 1778]
      ((lg00CkptLow.slotPair lg00Cert.weight 1766).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 1776).1.poly)
      3 [0] = true := by
  decide +kernel

theorem lg00LowPrt_p314_3 :
    realPart lg00Cert.weight lg00Cert.cfgLow [0, 1778]
      ((lg00CkptLow.slotPair lg00Cert.weight 1766).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 1776).1.poly)
      3 = some ([], 0) := by
  decide +kernel

end KAM.LG00Cert
