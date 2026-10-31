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
public import KAM.LG00Cert.Low.D10
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Low stage, module 673 (generated)

Pieces: Gp411_0_0 (group), Gp411_0_1 (group), Cp411_0_0 (chunk), Cp411_0_1 (chunk).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00LowPg_p411_0_0 :
    groupOk lg00Cert.cfgLow [0, 2433]
      ((lg00CkptLow.slotPair lg00Cert.weight 1777).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 2416).1.poly)
      0 [0] = true := by
  decide +kernel

theorem lg00LowPg_p411_0_1 :
    groupOk lg00Cert.cfgLow [0, 2433]
      ((lg00CkptLow.slotPair lg00Cert.weight 1777).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 2416).1.poly)
      0 [1] = true := by
  decide +kernel

theorem lg00LowCk_p411_0_0 :
    chunkOk lg00Cert.cfgLow lg00Cert.weight [0, 2433] 0 59 0 lg00LowCh_p411_0_0 = true := by
  decide +kernel

theorem lg00LowCk_p411_0_1 :
    chunkOk lg00Cert.cfgLow lg00Cert.weight [0, 2433] 0 59 1500 lg00LowCh_p411_0_1 = true := by
  decide +kernel

end KAM.LG00Cert
