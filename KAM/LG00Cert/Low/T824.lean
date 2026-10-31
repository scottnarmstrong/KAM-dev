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
public import KAM.LG00Cert.Low.D13
public import KAM.LG00Cert.Low.T823
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Low stage, module 824 (generated)

Pieces: Cq472_0_3 (chunk), Cq472_0_4 (chunk), Cq472_0_5 (chunk), Cq472_0_6 (chunk), Hq472_0 (head),
  Rq472_0 (part).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00LowCk_q472_0_3 :
    chunkOk (lg00Cert.cfgLow.forWitness 3 2772) lg00Cert.weight [3] 0 100 4500 lg00LowCh_q472_0_3 =
      true := by
  decide +kernel

theorem lg00LowCk_q472_0_4 :
    chunkOk (lg00Cert.cfgLow.forWitness 3 2772) lg00Cert.weight [3] 0 100 6000 lg00LowCh_q472_0_4 =
      true := by
  decide +kernel

theorem lg00LowCk_q472_0_5 :
    chunkOk (lg00Cert.cfgLow.forWitness 3 2772) lg00Cert.weight [3] 0 100 7500 lg00LowCh_q472_0_5 =
      true := by
  decide +kernel

theorem lg00LowCk_q472_0_6 :
    chunkOk (lg00Cert.cfgLow.forWitness 3 2772) lg00Cert.weight [3] 0 100 9000 lg00LowCh_q472_0_6 =
      true := by
  decide +kernel

theorem lg00LowHd_q472_0 :
    partHeadOk (lg00Cert.cfgLow.forWitness 3 2772) [3]
      ((SqrtWitness.model (lg00Cert.wit.sqrtWit.getD 1 (0, ⟨⟨[]⟩, 0, 0⟩)).2).poly)
      ((SqrtWitness.model (lg00Cert.wit.sqrtWit.getD 1 (0, ⟨⟨[]⟩, 0, 0⟩)).2).poly)
      0 128 100 0 (chunksLen [lg00LowCh_q472_0_0, lg00LowCh_q472_0_1, lg00LowCh_q472_0_2,
        lg00LowCh_q472_0_3, lg00LowCh_q472_0_4, lg00LowCh_q472_0_5, lg00LowCh_q472_0_6]) = true
    := by
  decide +kernel

theorem lg00LowPrt_q472_0 :
    realPart lg00Cert.weight (lg00Cert.cfgLow.forWitness 3 2772) [3]
      ((SqrtWitness.model (lg00Cert.wit.sqrtWit.getD 1 (0, ⟨⟨[]⟩, 0, 0⟩)).2).poly)
      ((SqrtWitness.model (lg00Cert.wit.sqrtWit.getD 1 (0, ⟨⟨[]⟩, 0, 0⟩)).2).poly)
      0 = some (chunksPart lg00Cert.weight 128 100 [lg00LowCh_q472_0_0, lg00LowCh_q472_0_1,
        lg00LowCh_q472_0_2, lg00LowCh_q472_0_3, lg00LowCh_q472_0_4, lg00LowCh_q472_0_5,
        lg00LowCh_q472_0_6]) :=
  realPart_of_chunks lg00LowHd_q472_0 (ChunksOk.cons lg00LowCk_q472_0_0 (ChunksOk.cons
    lg00LowCk_q472_0_1 (ChunksOk.cons lg00LowCk_q472_0_2 (ChunksOk.cons lg00LowCk_q472_0_3
    (ChunksOk.cons lg00LowCk_q472_0_4 (ChunksOk.cons lg00LowCk_q472_0_5 (ChunksOk.cons
    lg00LowCk_q472_0_6 ChunksOk.nil)))))))

end KAM.LG00Cert
