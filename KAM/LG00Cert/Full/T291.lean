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
public import KAM.LG00Cert.Full.Ckpt
public import KAM.LG00Cert.Full.D9
public import KAM.LG00Cert.Kernel.PlanSplit
public import KAM.LG00Cert.Kernel.SegFast
public import KAM.LG00Cert.Kernel.WitMemo
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Full stage, module 291 (generated)

Pieces: Cx202_0_3_0 (chunk), Cx202_0_3_1 (chunk), Cx202_0_3_2 (chunk), Cx202_0_3_3 (chunk).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00FullCk_x202_0_3_0 :
    chunkOk (lg00Cert.cfgFull.forWitness 1 (lg00Cert.wit.expWit.length + 19)) lg00Cert.weight [1,
      0] 3 92 0 lg00FullCh_x202_0_3_0 = true := by
  decide +kernel

theorem lg00FullCk_x202_0_3_1 :
    chunkOk (lg00Cert.cfgFull.forWitness 1 (lg00Cert.wit.expWit.length + 19)) lg00Cert.weight [1,
      0] 3 92 1500 lg00FullCh_x202_0_3_1 = true := by
  decide +kernel

theorem lg00FullCk_x202_0_3_2 :
    chunkOk (lg00Cert.cfgFull.forWitness 1 (lg00Cert.wit.expWit.length + 19)) lg00Cert.weight [1,
      0] 3 92 3000 lg00FullCh_x202_0_3_2 = true := by
  decide +kernel

theorem lg00FullCk_x202_0_3_3 :
    chunkOk (lg00Cert.cfgFull.forWitness 1 (lg00Cert.wit.expWit.length + 19)) lg00Cert.weight [1,
      0] 3 92 4500 lg00FullCh_x202_0_3_3 = true := by
  decide +kernel

end KAM.LG00Cert
