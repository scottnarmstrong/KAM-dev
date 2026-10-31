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
public import KAM.LG00Cert.Kernel.PlanSplit
public import KAM.LG00Cert.Kernel.SegFast
public import KAM.LG00Cert.Kernel.WitMemo
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Full stage, module 502 (generated)

Pieces: Cvq318_1 (decide), Gq318_1_0 (group), Rq318_1 (part), Cvq318_2 (decide), Gq318_2_0 (group),
  Rq318_2 (part), Cvq318_3 (decide), Gq318_3_0 (group), Rq318_3 (part).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00FullCv_q318_1 :
    coverOk (lg00Cert.cfgFull.forWitness 3 2772) [3] 1 [[0]] = true := by
  decide +kernel

theorem lg00FullPg_q318_1_0 :
    groupOk (lg00Cert.cfgFull.forWitness 3 2772) [3]
      ((SqrtWitness.model (lg00Cert.wit.sqrtWit.getD 1 (0, ⟨⟨[]⟩, 0, 0⟩)).2).poly)
      ((SqrtWitness.model (lg00Cert.wit.sqrtWit.getD 1 (0, ⟨⟨[]⟩, 0, 0⟩)).2).poly)
      1 [0] = true := by
  decide +kernel

theorem lg00FullPrt_q318_1 :
    realPart lg00Cert.weight (lg00Cert.cfgFull.forWitness 3 2772) [3]
      ((SqrtWitness.model (lg00Cert.wit.sqrtWit.getD 1 (0, ⟨⟨[]⟩, 0, 0⟩)).2).poly)
      ((SqrtWitness.model (lg00Cert.wit.sqrtWit.getD 1 (0, ⟨⟨[]⟩, 0, 0⟩)).2).poly)
      1 = some ([], 0) := by
  decide +kernel

theorem lg00FullCv_q318_2 :
    coverOk (lg00Cert.cfgFull.forWitness 3 2772) [3] 2 [[0]] = true := by
  decide +kernel

theorem lg00FullPg_q318_2_0 :
    groupOk (lg00Cert.cfgFull.forWitness 3 2772) [3]
      ((SqrtWitness.model (lg00Cert.wit.sqrtWit.getD 1 (0, ⟨⟨[]⟩, 0, 0⟩)).2).poly)
      ((SqrtWitness.model (lg00Cert.wit.sqrtWit.getD 1 (0, ⟨⟨[]⟩, 0, 0⟩)).2).poly)
      2 [0] = true := by
  decide +kernel

theorem lg00FullPrt_q318_2 :
    realPart lg00Cert.weight (lg00Cert.cfgFull.forWitness 3 2772) [3]
      ((SqrtWitness.model (lg00Cert.wit.sqrtWit.getD 1 (0, ⟨⟨[]⟩, 0, 0⟩)).2).poly)
      ((SqrtWitness.model (lg00Cert.wit.sqrtWit.getD 1 (0, ⟨⟨[]⟩, 0, 0⟩)).2).poly)
      2 = some ([], 0) := by
  decide +kernel

theorem lg00FullCv_q318_3 :
    coverOk (lg00Cert.cfgFull.forWitness 3 2772) [3] 3 [[0]] = true := by
  decide +kernel

theorem lg00FullPg_q318_3_0 :
    groupOk (lg00Cert.cfgFull.forWitness 3 2772) [3]
      ((SqrtWitness.model (lg00Cert.wit.sqrtWit.getD 1 (0, ⟨⟨[]⟩, 0, 0⟩)).2).poly)
      ((SqrtWitness.model (lg00Cert.wit.sqrtWit.getD 1 (0, ⟨⟨[]⟩, 0, 0⟩)).2).poly)
      3 [0] = true := by
  decide +kernel

theorem lg00FullPrt_q318_3 :
    realPart lg00Cert.weight (lg00Cert.cfgFull.forWitness 3 2772) [3]
      ((SqrtWitness.model (lg00Cert.wit.sqrtWit.getD 1 (0, ⟨⟨[]⟩, 0, 0⟩)).2).poly)
      ((SqrtWitness.model (lg00Cert.wit.sqrtWit.getD 1 (0, ⟨⟨[]⟩, 0, 0⟩)).2).poly)
      3 = some ([], 0) := by
  decide +kernel

end KAM.LG00Cert
