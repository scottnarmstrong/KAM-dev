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
public import KAM.LG00Cert.Low.D20
public import KAM.LG00Cert.Low.D21
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Low stage, module 1456 (generated)

Pieces: Cx930_0_3_2 (chunk), Cx930_0_3_3 (chunk), Cx930_0_3_4 (chunk), Cx930_0_3_5 (chunk).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00LowCk_x930_0_3_2 :
    chunkOk (lg00Cert.cfgLow.forWitness 1 (lg00Cert.wit.expWit.length + 17)) lg00Cert.weight [1, 0]
      3 102 3000 lg00LowCh_x930_0_3_2 = true := by
  decide +kernel

theorem lg00LowCk_x930_0_3_3 :
    chunkOk (lg00Cert.cfgLow.forWitness 1 (lg00Cert.wit.expWit.length + 17)) lg00Cert.weight [1, 0]
      3 102 4500 lg00LowCh_x930_0_3_3 = true := by
  decide +kernel

theorem lg00LowCk_x930_0_3_4 :
    chunkOk (lg00Cert.cfgLow.forWitness 1 (lg00Cert.wit.expWit.length + 17)) lg00Cert.weight [1, 0]
      3 102 6000 lg00LowCh_x930_0_3_4 = true := by
  decide +kernel

theorem lg00LowCk_x930_0_3_5 :
    chunkOk (lg00Cert.cfgLow.forWitness 1 (lg00Cert.wit.expWit.length + 17)) lg00Cert.weight [1, 0]
      3 102 7500 lg00LowCh_x930_0_3_5 = true := by
  decide +kernel

end KAM.LG00Cert
