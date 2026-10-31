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
public import KAM.LG00Cert.Low.D2
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Low stage, module 128 (generated)

Pieces: Gp72_0_0 (group), Gp72_0_1 (group), Cp72_0_0 (chunk), Cp72_0_1 (chunk), Cp72_0_2 (chunk).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00LowPg_p72_0_0 :
    groupOk lg00Cert.cfgLow [0, 312]
      ((lg00CkptLow.slotPair lg00Cert.weight 186).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 307).1.poly)
      0 [0] = true := by
  decide +kernel

theorem lg00LowPg_p72_0_1 :
    groupOk lg00Cert.cfgLow [0, 312]
      ((lg00CkptLow.slotPair lg00Cert.weight 186).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 307).1.poly)
      0 [1] = true := by
  decide +kernel

theorem lg00LowCk_p72_0_0 :
    chunkOk lg00Cert.cfgLow lg00Cert.weight [0, 312] 0 54 0 lg00LowCh_p72_0_0 = true := by
  decide +kernel

theorem lg00LowCk_p72_0_1 :
    chunkOk lg00Cert.cfgLow lg00Cert.weight [0, 312] 0 54 1500 lg00LowCh_p72_0_1 = true := by
  decide +kernel

theorem lg00LowCk_p72_0_2 :
    chunkOk lg00Cert.cfgLow lg00Cert.weight [0, 312] 0 54 3000 lg00LowCh_p72_0_2 = true := by
  decide +kernel

end KAM.LG00Cert
