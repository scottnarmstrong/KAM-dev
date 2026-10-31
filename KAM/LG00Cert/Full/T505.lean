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
public import KAM.LG00Cert.Full.D14
public import KAM.LG00Cert.Kernel.PlanSplit
public import KAM.LG00Cert.Kernel.SegFast
public import KAM.LG00Cert.Kernel.WitMemo
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Full stage, module 505 (generated)

Pieces: Gi319_0_2 (group), Ci319_0_0 (chunk), Ci319_0_1 (chunk), Ci319_0_2 (chunk).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00FullPg_i319_0_2 :
    groupOk (lg00Cert.cfgFull.forWitness 2 1) [2]
      ((lg00Cert.wit.invWit.getD 1 ⟨[]⟩))
      ((lg00CkptFull.slotPair lg00Cert.weight 2772).1.poly)
      0 [2] = true := by
  decide +kernel

theorem lg00FullCk_i319_0_0 :
    chunkOk (lg00Cert.cfgFull.forWitness 2 1) lg00Cert.weight [2] 0 102 0 lg00FullCh_i319_0_0 =
      true := by
  decide +kernel

theorem lg00FullCk_i319_0_1 :
    chunkOk (lg00Cert.cfgFull.forWitness 2 1) lg00Cert.weight [2] 0 102 1500 lg00FullCh_i319_0_1 =
      true := by
  decide +kernel

theorem lg00FullCk_i319_0_2 :
    chunkOk (lg00Cert.cfgFull.forWitness 2 1) lg00Cert.weight [2] 0 102 3000 lg00FullCh_i319_0_2 =
      true := by
  decide +kernel

end KAM.LG00Cert
