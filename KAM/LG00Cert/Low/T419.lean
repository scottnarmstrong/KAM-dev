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
# LG00 Low stage, module 419 (generated)

Pieces: S261 (segment), S262 (segment), Cvp263_0 (decide), Gp263_0_0 (group), Rp263_0 (part),
  Cvp263_1 (decide).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00SegLow_261 :
    lg00CkptLow.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00Cert.cfgLow
      lg00Cert.piEnc 261 = true := by
  rw [segOk_eq_fast]
  decide +kernel

theorem lg00SegLow_262 :
    lg00CkptLow.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00Cert.cfgLow
      lg00Cert.piEnc 262 = true := by
  rw [segOk_eq_fast]
  decide +kernel

theorem lg00LowCv_p263_0 :
    coverOk lg00Cert.cfgLow [0, 1501] 0 [[0]] = true := by
  decide +kernel

theorem lg00LowPg_p263_0_0 :
    groupOk lg00Cert.cfgLow [0, 1501]
      ((lg00CkptLow.slotPair lg00Cert.weight 849).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 1486).1.poly)
      0 [0] = true := by
  decide +kernel

theorem lg00LowPrt_p263_0 :
    realPart lg00Cert.weight lg00Cert.cfgLow [0, 1501]
      ((lg00CkptLow.slotPair lg00Cert.weight 849).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 1486).1.poly)
      0 = some ([], 0) := by
  decide +kernel

theorem lg00LowCv_p263_1 :
    coverOk lg00Cert.cfgLow [0, 1501] 1 [[0]] = true := by
  decide +kernel

end KAM.LG00Cert
