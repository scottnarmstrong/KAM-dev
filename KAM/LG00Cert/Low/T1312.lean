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
# LG00 Low stage, module 1312 (generated)

Pieces: S798 (segment), Cvp799_0 (decide), Gp799_0_0 (group), Gp799_0_1 (group).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00SegLow_798 :
    lg00CkptLow.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00Cert.cfgLow
      lg00Cert.piEnc 798 = true := by
  rw [segOk_eq_fast]
  decide +kernel

theorem lg00LowCv_p799_0 :
    coverOk lg00Cert.cfgLow [0, 5093] 0 [[0], [1], [2]] = true := by
  decide +kernel

theorem lg00LowPg_p799_0_0 :
    groupOk lg00Cert.cfgLow [0, 5093]
      ((lg00CkptLow.slotPair lg00Cert.weight 4559).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 5077).1.poly)
      0 [0] = true := by
  decide +kernel

theorem lg00LowPg_p799_0_1 :
    groupOk lg00Cert.cfgLow [0, 5093]
      ((lg00CkptLow.slotPair lg00Cert.weight 4559).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 5077).1.poly)
      0 [1] = true := by
  decide +kernel

end KAM.LG00Cert
