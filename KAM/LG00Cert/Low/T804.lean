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
public import KAM.LG00Cert.Low.T803
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Low stage, module 804 (generated)

Pieces: Cq466_0_2 (chunk), Cq466_0_3 (chunk), Cq466_0_4 (chunk), Hq466_0 (head), Rq466_0 (part),
  Cvq466_1 (decide), Gq466_1_0 (group).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00LowCk_q466_0_2 :
    chunkOk (lg00Cert.cfgLow.forWitness 3 2745) lg00Cert.weight [3] 0 84 3000 lg00LowCh_q466_0_2 =
      true := by
  decide +kernel

theorem lg00LowCk_q466_0_3 :
    chunkOk (lg00Cert.cfgLow.forWitness 3 2745) lg00Cert.weight [3] 0 84 4500 lg00LowCh_q466_0_3 =
      true := by
  decide +kernel

theorem lg00LowCk_q466_0_4 :
    chunkOk (lg00Cert.cfgLow.forWitness 3 2745) lg00Cert.weight [3] 0 84 6000 lg00LowCh_q466_0_4 =
      true := by
  decide +kernel

theorem lg00LowHd_q466_0 :
    partHeadOk (lg00Cert.cfgLow.forWitness 3 2745) [3]
      ((SqrtWitness.model (lg00Cert.wit.sqrtWit.getD 0 (0, ⟨⟨[]⟩, 0, 0⟩)).2).poly)
      ((SqrtWitness.model (lg00Cert.wit.sqrtWit.getD 0 (0, ⟨⟨[]⟩, 0, 0⟩)).2).poly)
      0 128 84 0 (chunksLen [lg00LowCh_q466_0_0, lg00LowCh_q466_0_1, lg00LowCh_q466_0_2,
        lg00LowCh_q466_0_3, lg00LowCh_q466_0_4]) = true := by
  decide +kernel

theorem lg00LowPrt_q466_0 :
    realPart lg00Cert.weight (lg00Cert.cfgLow.forWitness 3 2745) [3]
      ((SqrtWitness.model (lg00Cert.wit.sqrtWit.getD 0 (0, ⟨⟨[]⟩, 0, 0⟩)).2).poly)
      ((SqrtWitness.model (lg00Cert.wit.sqrtWit.getD 0 (0, ⟨⟨[]⟩, 0, 0⟩)).2).poly)
      0 = some (chunksPart lg00Cert.weight 128 84 [lg00LowCh_q466_0_0, lg00LowCh_q466_0_1,
        lg00LowCh_q466_0_2, lg00LowCh_q466_0_3, lg00LowCh_q466_0_4]) :=
  realPart_of_chunks lg00LowHd_q466_0 (ChunksOk.cons lg00LowCk_q466_0_0 (ChunksOk.cons
    lg00LowCk_q466_0_1 (ChunksOk.cons lg00LowCk_q466_0_2 (ChunksOk.cons lg00LowCk_q466_0_3
    (ChunksOk.cons lg00LowCk_q466_0_4 ChunksOk.nil)))))

theorem lg00LowCv_q466_1 :
    coverOk (lg00Cert.cfgLow.forWitness 3 2745) [3] 1 [[0]] = true := by
  decide +kernel

theorem lg00LowPg_q466_1_0 :
    groupOk (lg00Cert.cfgLow.forWitness 3 2745) [3]
      ((SqrtWitness.model (lg00Cert.wit.sqrtWit.getD 0 (0, ⟨⟨[]⟩, 0, 0⟩)).2).poly)
      ((SqrtWitness.model (lg00Cert.wit.sqrtWit.getD 0 (0, ⟨⟨[]⟩, 0, 0⟩)).2).poly)
      1 [0] = true := by
  decide +kernel

end KAM.LG00Cert
