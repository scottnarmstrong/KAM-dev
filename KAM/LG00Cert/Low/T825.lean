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
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Low stage, module 825 (generated)

Pieces: Cvq472_1 (decide), Gq472_1_0 (group), Rq472_1 (part), Cvq472_2 (decide), Gq472_2_0 (group),
  Rq472_2 (part), Cvq472_3 (decide), Gq472_3_0 (group), Rq472_3 (part).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00LowCv_q472_1 :
    coverOk (lg00Cert.cfgLow.forWitness 3 2772) [3] 1 [[0]] = true := by
  decide +kernel

theorem lg00LowPg_q472_1_0 :
    groupOk (lg00Cert.cfgLow.forWitness 3 2772) [3]
      ((SqrtWitness.model (lg00Cert.wit.sqrtWit.getD 1 (0, ⟨⟨[]⟩, 0, 0⟩)).2).poly)
      ((SqrtWitness.model (lg00Cert.wit.sqrtWit.getD 1 (0, ⟨⟨[]⟩, 0, 0⟩)).2).poly)
      1 [0] = true := by
  decide +kernel

theorem lg00LowPrt_q472_1 :
    realPart lg00Cert.weight (lg00Cert.cfgLow.forWitness 3 2772) [3]
      ((SqrtWitness.model (lg00Cert.wit.sqrtWit.getD 1 (0, ⟨⟨[]⟩, 0, 0⟩)).2).poly)
      ((SqrtWitness.model (lg00Cert.wit.sqrtWit.getD 1 (0, ⟨⟨[]⟩, 0, 0⟩)).2).poly)
      1 = some ([], 0) := by
  decide +kernel

theorem lg00LowCv_q472_2 :
    coverOk (lg00Cert.cfgLow.forWitness 3 2772) [3] 2 [[0]] = true := by
  decide +kernel

theorem lg00LowPg_q472_2_0 :
    groupOk (lg00Cert.cfgLow.forWitness 3 2772) [3]
      ((SqrtWitness.model (lg00Cert.wit.sqrtWit.getD 1 (0, ⟨⟨[]⟩, 0, 0⟩)).2).poly)
      ((SqrtWitness.model (lg00Cert.wit.sqrtWit.getD 1 (0, ⟨⟨[]⟩, 0, 0⟩)).2).poly)
      2 [0] = true := by
  decide +kernel

theorem lg00LowPrt_q472_2 :
    realPart lg00Cert.weight (lg00Cert.cfgLow.forWitness 3 2772) [3]
      ((SqrtWitness.model (lg00Cert.wit.sqrtWit.getD 1 (0, ⟨⟨[]⟩, 0, 0⟩)).2).poly)
      ((SqrtWitness.model (lg00Cert.wit.sqrtWit.getD 1 (0, ⟨⟨[]⟩, 0, 0⟩)).2).poly)
      2 = some ([], 0) := by
  decide +kernel

theorem lg00LowCv_q472_3 :
    coverOk (lg00Cert.cfgLow.forWitness 3 2772) [3] 3 [[0]] = true := by
  decide +kernel

theorem lg00LowPg_q472_3_0 :
    groupOk (lg00Cert.cfgLow.forWitness 3 2772) [3]
      ((SqrtWitness.model (lg00Cert.wit.sqrtWit.getD 1 (0, ⟨⟨[]⟩, 0, 0⟩)).2).poly)
      ((SqrtWitness.model (lg00Cert.wit.sqrtWit.getD 1 (0, ⟨⟨[]⟩, 0, 0⟩)).2).poly)
      3 [0] = true := by
  decide +kernel

theorem lg00LowPrt_q472_3 :
    realPart lg00Cert.weight (lg00Cert.cfgLow.forWitness 3 2772) [3]
      ((SqrtWitness.model (lg00Cert.wit.sqrtWit.getD 1 (0, ⟨⟨[]⟩, 0, 0⟩)).2).poly)
      ((SqrtWitness.model (lg00Cert.wit.sqrtWit.getD 1 (0, ⟨⟨[]⟩, 0, 0⟩)).2).poly)
      3 = some ([], 0) := by
  decide +kernel

end KAM.LG00Cert
