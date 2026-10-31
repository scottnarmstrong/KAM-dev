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
# LG00 Low stage, module 295 (generated)

Pieces: S157 (segment), Cvp158_0 (decide), Gp158_0_0 (group), Rp158_0 (part), Cvp158_1 (decide),
  Gp158_1_0 (group), Rp158_1 (part), Cvp158_2 (decide).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00SegLow_157 :
    lg00CkptLow.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00Cert.cfgLow
      lg00Cert.piEnc 157 = true := by
  rw [segOk_eq_fast]
  decide +kernel

theorem lg00LowCv_p158_0 :
    coverOk lg00Cert.cfgLow [0, 759] 0 [[0]] = true := by
  decide +kernel

theorem lg00LowPg_p158_0_0 :
    groupOk lg00Cert.cfgLow [0, 759]
      ((lg00CkptLow.slotPair lg00Cert.weight 407).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 729).1.poly)
      0 [0] = true := by
  decide +kernel

theorem lg00LowPrt_p158_0 :
    realPart lg00Cert.weight lg00Cert.cfgLow [0, 759]
      ((lg00CkptLow.slotPair lg00Cert.weight 407).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 729).1.poly)
      0 = some ([], 0) := by
  decide +kernel

theorem lg00LowCv_p158_1 :
    coverOk lg00Cert.cfgLow [0, 759] 1 [[0]] = true := by
  decide +kernel

theorem lg00LowPg_p158_1_0 :
    groupOk lg00Cert.cfgLow [0, 759]
      ((lg00CkptLow.slotPair lg00Cert.weight 407).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 729).1.poly)
      1 [0] = true := by
  decide +kernel

theorem lg00LowPrt_p158_1 :
    realPart lg00Cert.weight lg00Cert.cfgLow [0, 759]
      ((lg00CkptLow.slotPair lg00Cert.weight 407).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 729).1.poly)
      1 = some ([], 0) := by
  decide +kernel

theorem lg00LowCv_p158_2 :
    coverOk lg00Cert.cfgLow [0, 759] 2 [[0], [1], [2]] = true := by
  decide +kernel

end KAM.LG00Cert
