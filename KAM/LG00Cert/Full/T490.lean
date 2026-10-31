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
public import KAM.LG00Cert.Full.T489
public import KAM.LG00Cert.Kernel.PlanSplit
public import KAM.LG00Cert.Kernel.SegFast
public import KAM.LG00Cert.Kernel.WitMemo
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Full stage, module 490 (generated)

Pieces: Cq314_0_3 (chunk), Cq314_0_4 (chunk), Hq314_0 (head), Rq314_0 (part), Cvq314_1 (decide),
  Gq314_1_0 (group), Rq314_1 (part), Cvq314_2 (decide).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00FullCk_q314_0_3 :
    chunkOk (lg00Cert.cfgFull.forWitness 3 2745) lg00Cert.weight [3] 0 84 4500 lg00FullCh_q314_0_3
      = true := by
  decide +kernel

theorem lg00FullCk_q314_0_4 :
    chunkOk (lg00Cert.cfgFull.forWitness 3 2745) lg00Cert.weight [3] 0 84 6000 lg00FullCh_q314_0_4
      = true := by
  decide +kernel

theorem lg00FullHd_q314_0 :
    partHeadOk (lg00Cert.cfgFull.forWitness 3 2745) [3]
      ((SqrtWitness.model (lg00Cert.wit.sqrtWit.getD 0 (0, ⟨⟨[]⟩, 0, 0⟩)).2).poly)
      ((SqrtWitness.model (lg00Cert.wit.sqrtWit.getD 0 (0, ⟨⟨[]⟩, 0, 0⟩)).2).poly)
      0 128 84 0 (chunksLen [lg00FullCh_q314_0_0, lg00FullCh_q314_0_1, lg00FullCh_q314_0_2,
        lg00FullCh_q314_0_3, lg00FullCh_q314_0_4]) = true := by
  decide +kernel

theorem lg00FullPrt_q314_0 :
    realPart lg00Cert.weight (lg00Cert.cfgFull.forWitness 3 2745) [3]
      ((SqrtWitness.model (lg00Cert.wit.sqrtWit.getD 0 (0, ⟨⟨[]⟩, 0, 0⟩)).2).poly)
      ((SqrtWitness.model (lg00Cert.wit.sqrtWit.getD 0 (0, ⟨⟨[]⟩, 0, 0⟩)).2).poly)
      0 = some (chunksPart lg00Cert.weight 128 84 [lg00FullCh_q314_0_0, lg00FullCh_q314_0_1,
        lg00FullCh_q314_0_2, lg00FullCh_q314_0_3, lg00FullCh_q314_0_4]) :=
  realPart_of_chunks lg00FullHd_q314_0 (ChunksOk.cons lg00FullCk_q314_0_0 (ChunksOk.cons
    lg00FullCk_q314_0_1 (ChunksOk.cons lg00FullCk_q314_0_2 (ChunksOk.cons lg00FullCk_q314_0_3
    (ChunksOk.cons lg00FullCk_q314_0_4 ChunksOk.nil)))))

theorem lg00FullCv_q314_1 :
    coverOk (lg00Cert.cfgFull.forWitness 3 2745) [3] 1 [[0]] = true := by
  decide +kernel

theorem lg00FullPg_q314_1_0 :
    groupOk (lg00Cert.cfgFull.forWitness 3 2745) [3]
      ((SqrtWitness.model (lg00Cert.wit.sqrtWit.getD 0 (0, ⟨⟨[]⟩, 0, 0⟩)).2).poly)
      ((SqrtWitness.model (lg00Cert.wit.sqrtWit.getD 0 (0, ⟨⟨[]⟩, 0, 0⟩)).2).poly)
      1 [0] = true := by
  decide +kernel

theorem lg00FullPrt_q314_1 :
    realPart lg00Cert.weight (lg00Cert.cfgFull.forWitness 3 2745) [3]
      ((SqrtWitness.model (lg00Cert.wit.sqrtWit.getD 0 (0, ⟨⟨[]⟩, 0, 0⟩)).2).poly)
      ((SqrtWitness.model (lg00Cert.wit.sqrtWit.getD 0 (0, ⟨⟨[]⟩, 0, 0⟩)).2).poly)
      1 = some ([], 0) := by
  decide +kernel

theorem lg00FullCv_q314_2 :
    coverOk (lg00Cert.cfgFull.forWitness 3 2745) [3] 2 [[0]] = true := by
  decide +kernel

end KAM.LG00Cert
