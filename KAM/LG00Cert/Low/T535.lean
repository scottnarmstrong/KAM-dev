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
public import KAM.LG00Cert.Low.D8
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Low stage, module 535 (generated)

Pieces: Gp305_2_1 (group), Gp305_2_2 (group), Cp305_2_0 (chunk), Cp305_2_1 (chunk).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00LowPg_p305_2_1 :
    groupOk lg00Cert.cfgLow [0, 1733]
      ((lg00CkptLow.slotPair lg00Cert.weight 1653).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 1726).1.poly)
      2 [1] = true := by
  decide +kernel

theorem lg00LowPg_p305_2_2 :
    groupOk lg00Cert.cfgLow [0, 1733]
      ((lg00CkptLow.slotPair lg00Cert.weight 1653).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 1726).1.poly)
      2 [2] = true := by
  decide +kernel

theorem lg00LowCk_p305_2_0 :
    chunkOk lg00Cert.cfgLow lg00Cert.weight [0, 1733] 2 87 0 lg00LowCh_p305_2_0 = true := by
  decide +kernel

theorem lg00LowCk_p305_2_1 :
    chunkOk lg00Cert.cfgLow lg00Cert.weight [0, 1733] 2 87 1500 lg00LowCh_p305_2_1 = true := by
  decide +kernel

end KAM.LG00Cert
