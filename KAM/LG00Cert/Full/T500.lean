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
# LG00 Full stage, module 500 (generated)

Pieces: Gq318_0_2 (group), Cq318_0_0 (chunk), Cq318_0_1 (chunk), Cq318_0_2 (chunk).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00FullPg_q318_0_2 :
    groupOk (lg00Cert.cfgFull.forWitness 3 2772) [3]
      ((SqrtWitness.model (lg00Cert.wit.sqrtWit.getD 1 (0, ⟨⟨[]⟩, 0, 0⟩)).2).poly)
      ((SqrtWitness.model (lg00Cert.wit.sqrtWit.getD 1 (0, ⟨⟨[]⟩, 0, 0⟩)).2).poly)
      0 [2] = true := by
  decide +kernel

theorem lg00FullCk_q318_0_0 :
    chunkOk (lg00Cert.cfgFull.forWitness 3 2772) lg00Cert.weight [3] 0 100 0 lg00FullCh_q318_0_0 =
      true := by
  decide +kernel

theorem lg00FullCk_q318_0_1 :
    chunkOk (lg00Cert.cfgFull.forWitness 3 2772) lg00Cert.weight [3] 0 100 1500 lg00FullCh_q318_0_1
      = true := by
  decide +kernel

theorem lg00FullCk_q318_0_2 :
    chunkOk (lg00Cert.cfgFull.forWitness 3 2772) lg00Cert.weight [3] 0 100 3000 lg00FullCh_q318_0_2
      = true := by
  decide +kernel

end KAM.LG00Cert
