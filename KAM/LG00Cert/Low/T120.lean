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
# LG00 Low stage, module 120 (generated)

Pieces: S68 (segment), S69 (segment), Cvp70_0 (decide), Gp70_0_0 (group), Rp70_0 (part), Cvp70_1
  (decide), Gp70_1_0 (group).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00SegLow_68 :
    lg00CkptLow.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00Cert.cfgLow
      lg00Cert.piEnc 68 = true := by
  rw [segOk_eq_fast]
  decide +kernel

theorem lg00SegLow_69 :
    lg00CkptLow.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00Cert.cfgLow
      lg00Cert.piEnc 69 = true := by
  rw [segOk_eq_fast]
  decide +kernel

theorem lg00LowCv_p70_0 :
    coverOk lg00Cert.cfgLow [0, 310] 0 [[0]] = true := by
  decide +kernel

theorem lg00LowPg_p70_0_0 :
    groupOk lg00Cert.cfgLow [0, 310]
      ((lg00CkptLow.slotPair lg00Cert.weight 186).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 306).1.poly)
      0 [0] = true := by
  decide +kernel

theorem lg00LowPrt_p70_0 :
    realPart lg00Cert.weight lg00Cert.cfgLow [0, 310]
      ((lg00CkptLow.slotPair lg00Cert.weight 186).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 306).1.poly)
      0 = some ([], 0) := by
  decide +kernel

theorem lg00LowCv_p70_1 :
    coverOk lg00Cert.cfgLow [0, 310] 1 [[0]] = true := by
  decide +kernel

theorem lg00LowPg_p70_1_0 :
    groupOk lg00Cert.cfgLow [0, 310]
      ((lg00CkptLow.slotPair lg00Cert.weight 186).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 306).1.poly)
      1 [0] = true := by
  decide +kernel

end KAM.LG00Cert
