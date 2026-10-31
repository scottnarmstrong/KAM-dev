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
public import KAM.LG00Cert.Low.D28
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Low stage, module 1874 (generated)

Pieces: Gp1146_0_0 (group), Gp1146_0_1 (group), Cp1146_0_0 (chunk), Cp1146_0_1 (chunk).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00LowPg_p1146_0_0 :
    groupOk lg00Cert.cfgLow [0, 7283]
      ((lg00CkptLow.slotPair lg00Cert.weight 2809).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 7200).1.poly)
      0 [0] = true := by
  decide +kernel

theorem lg00LowPg_p1146_0_1 :
    groupOk lg00Cert.cfgLow [0, 7283]
      ((lg00CkptLow.slotPair lg00Cert.weight 2809).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 7200).1.poly)
      0 [1] = true := by
  decide +kernel

theorem lg00LowCk_p1146_0_0 :
    chunkOk lg00Cert.cfgLow lg00Cert.weight [0, 7283] 0 81 0 lg00LowCh_p1146_0_0 = true := by
  decide +kernel

theorem lg00LowCk_p1146_0_1 :
    chunkOk lg00Cert.cfgLow lg00Cert.weight [0, 7283] 0 81 1500 lg00LowCh_p1146_0_1 = true := by
  decide +kernel

end KAM.LG00Cert
