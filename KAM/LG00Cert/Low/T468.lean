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
public import KAM.LG00Cert.Low.D7
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Low stage, module 468 (generated)

Pieces: Gp276_2_1 (group), Cp276_2_0 (chunk), Cp276_2_1 (chunk), Cp276_2_2 (chunk).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00LowPg_p276_2_1 :
    groupOk lg00Cert.cfgLow [0, 1514]
      ((lg00CkptLow.slotPair lg00Cert.weight 850).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 1487).1.poly)
      2 [1] = true := by
  decide +kernel

theorem lg00LowCk_p276_2_0 :
    chunkOk lg00Cert.cfgLow lg00Cert.weight [0, 1514] 2 64 0 lg00LowCh_p276_2_0 = true := by
  decide +kernel

theorem lg00LowCk_p276_2_1 :
    chunkOk lg00Cert.cfgLow lg00Cert.weight [0, 1514] 2 64 1500 lg00LowCh_p276_2_1 = true := by
  decide +kernel

theorem lg00LowCk_p276_2_2 :
    chunkOk lg00Cert.cfgLow lg00Cert.weight [0, 1514] 2 64 3000 lg00LowCh_p276_2_2 = true := by
  decide +kernel

end KAM.LG00Cert
