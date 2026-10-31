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
public import KAM.LG00Cert.Low.D12
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Low stage, module 803 (generated)

Pieces: Gq466_0_1 (group), Gq466_0_2 (group), Cq466_0_0 (chunk), Cq466_0_1 (chunk).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00LowPg_q466_0_1 :
    groupOk (lg00Cert.cfgLow.forWitness 3 2745) [3]
      ((SqrtWitness.model (lg00Cert.wit.sqrtWit.getD 0 (0, ⟨⟨[]⟩, 0, 0⟩)).2).poly)
      ((SqrtWitness.model (lg00Cert.wit.sqrtWit.getD 0 (0, ⟨⟨[]⟩, 0, 0⟩)).2).poly)
      0 [1] = true := by
  decide +kernel

theorem lg00LowPg_q466_0_2 :
    groupOk (lg00Cert.cfgLow.forWitness 3 2745) [3]
      ((SqrtWitness.model (lg00Cert.wit.sqrtWit.getD 0 (0, ⟨⟨[]⟩, 0, 0⟩)).2).poly)
      ((SqrtWitness.model (lg00Cert.wit.sqrtWit.getD 0 (0, ⟨⟨[]⟩, 0, 0⟩)).2).poly)
      0 [2] = true := by
  decide +kernel

theorem lg00LowCk_q466_0_0 :
    chunkOk (lg00Cert.cfgLow.forWitness 3 2745) lg00Cert.weight [3] 0 84 0 lg00LowCh_q466_0_0 =
      true := by
  decide +kernel

theorem lg00LowCk_q466_0_1 :
    chunkOk (lg00Cert.cfgLow.forWitness 3 2745) lg00Cert.weight [3] 0 84 1500 lg00LowCh_q466_0_1 =
      true := by
  decide +kernel

end KAM.LG00Cert
