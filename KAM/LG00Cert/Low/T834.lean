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
public import KAM.LG00Cert.Low.D13
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Low stage, module 834 (generated)

Pieces: Cp474_0_3 (chunk), Cp474_0_4 (chunk), Cp474_0_5 (chunk), Cp474_0_6 (chunk), Cp474_0_7
  (chunk).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00LowCk_p474_0_3 :
    chunkOk lg00Cert.cfgLow lg00Cert.weight [0, 2774] 0 104 4500 lg00LowCh_p474_0_3 = true := by
  decide +kernel

theorem lg00LowCk_p474_0_4 :
    chunkOk lg00Cert.cfgLow lg00Cert.weight [0, 2774] 0 104 6000 lg00LowCh_p474_0_4 = true := by
  decide +kernel

theorem lg00LowCk_p474_0_5 :
    chunkOk lg00Cert.cfgLow lg00Cert.weight [0, 2774] 0 104 7500 lg00LowCh_p474_0_5 = true := by
  decide +kernel

theorem lg00LowCk_p474_0_6 :
    chunkOk lg00Cert.cfgLow lg00Cert.weight [0, 2774] 0 104 9000 lg00LowCh_p474_0_6 = true := by
  decide +kernel

theorem lg00LowCk_p474_0_7 :
    chunkOk lg00Cert.cfgLow lg00Cert.weight [0, 2774] 0 104 10500 lg00LowCh_p474_0_7 = true := by
  decide +kernel

end KAM.LG00Cert
