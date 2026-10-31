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
# LG00 Low stage, module 1548 (generated)

Pieces: S964 (segment), Cvp965_0 (decide), Gp965_0_0 (group), Rp965_0 (part), Cvp965_1 (decide),
  Gp965_1_0 (group), Rp965_1 (part), Cvp965_2 (decide).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00SegLow_964 :
    lg00CkptLow.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00Cert.cfgLow
      lg00Cert.piEnc 964 = true := by
  rw [segOk_eq_fast]
  decide +kernel

theorem lg00LowCv_p965_0 :
    coverOk lg00Cert.cfgLow [0, 6244] 0 [[0]] = true := by
  decide +kernel

theorem lg00LowPg_p965_0_0 :
    groupOk lg00Cert.cfgLow [0, 6244]
      ((lg00CkptLow.slotPair lg00Cert.weight 5152).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 6214).1.poly)
      0 [0] = true := by
  decide +kernel

theorem lg00LowPrt_p965_0 :
    realPart lg00Cert.weight lg00Cert.cfgLow [0, 6244]
      ((lg00CkptLow.slotPair lg00Cert.weight 5152).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 6214).1.poly)
      0 = some ([], 0) := by
  decide +kernel

theorem lg00LowCv_p965_1 :
    coverOk lg00Cert.cfgLow [0, 6244] 1 [[0]] = true := by
  decide +kernel

theorem lg00LowPg_p965_1_0 :
    groupOk lg00Cert.cfgLow [0, 6244]
      ((lg00CkptLow.slotPair lg00Cert.weight 5152).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 6214).1.poly)
      1 [0] = true := by
  decide +kernel

theorem lg00LowPrt_p965_1 :
    realPart lg00Cert.weight lg00Cert.cfgLow [0, 6244]
      ((lg00CkptLow.slotPair lg00Cert.weight 5152).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 6214).1.poly)
      1 = some ([], 0) := by
  decide +kernel

theorem lg00LowCv_p965_2 :
    coverOk lg00Cert.cfgLow [0, 6244] 2 [[0], [1], [2]] = true := by
  decide +kernel

end KAM.LG00Cert
