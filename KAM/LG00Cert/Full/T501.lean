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
public import KAM.LG00Cert.Full.T500
public import KAM.LG00Cert.Kernel.PlanSplit
public import KAM.LG00Cert.Kernel.SegFast
public import KAM.LG00Cert.Kernel.WitMemo
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Full stage, module 501 (generated)

Pieces: Cq318_0_3 (chunk), Cq318_0_4 (chunk), Cq318_0_5 (chunk), Cq318_0_6 (chunk), Hq318_0 (head),
  Rq318_0 (part).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00FullCk_q318_0_3 :
    chunkOk (lg00Cert.cfgFull.forWitness 3 2772) lg00Cert.weight [3] 0 100 4500 lg00FullCh_q318_0_3
      = true := by
  decide +kernel

theorem lg00FullCk_q318_0_4 :
    chunkOk (lg00Cert.cfgFull.forWitness 3 2772) lg00Cert.weight [3] 0 100 6000 lg00FullCh_q318_0_4
      = true := by
  decide +kernel

theorem lg00FullCk_q318_0_5 :
    chunkOk (lg00Cert.cfgFull.forWitness 3 2772) lg00Cert.weight [3] 0 100 7500 lg00FullCh_q318_0_5
      = true := by
  decide +kernel

theorem lg00FullCk_q318_0_6 :
    chunkOk (lg00Cert.cfgFull.forWitness 3 2772) lg00Cert.weight [3] 0 100 9000 lg00FullCh_q318_0_6
      = true := by
  decide +kernel

theorem lg00FullHd_q318_0 :
    partHeadOk (lg00Cert.cfgFull.forWitness 3 2772) [3]
      ((SqrtWitness.model (lg00Cert.wit.sqrtWit.getD 1 (0, ⟨⟨[]⟩, 0, 0⟩)).2).poly)
      ((SqrtWitness.model (lg00Cert.wit.sqrtWit.getD 1 (0, ⟨⟨[]⟩, 0, 0⟩)).2).poly)
      0 128 100 0 (chunksLen [lg00FullCh_q318_0_0, lg00FullCh_q318_0_1, lg00FullCh_q318_0_2,
        lg00FullCh_q318_0_3, lg00FullCh_q318_0_4, lg00FullCh_q318_0_5, lg00FullCh_q318_0_6]) = true
    := by
  decide +kernel

theorem lg00FullPrt_q318_0 :
    realPart lg00Cert.weight (lg00Cert.cfgFull.forWitness 3 2772) [3]
      ((SqrtWitness.model (lg00Cert.wit.sqrtWit.getD 1 (0, ⟨⟨[]⟩, 0, 0⟩)).2).poly)
      ((SqrtWitness.model (lg00Cert.wit.sqrtWit.getD 1 (0, ⟨⟨[]⟩, 0, 0⟩)).2).poly)
      0 = some (chunksPart lg00Cert.weight 128 100 [lg00FullCh_q318_0_0, lg00FullCh_q318_0_1,
        lg00FullCh_q318_0_2, lg00FullCh_q318_0_3, lg00FullCh_q318_0_4, lg00FullCh_q318_0_5,
        lg00FullCh_q318_0_6]) :=
  realPart_of_chunks lg00FullHd_q318_0 (ChunksOk.cons lg00FullCk_q318_0_0 (ChunksOk.cons
    lg00FullCk_q318_0_1 (ChunksOk.cons lg00FullCk_q318_0_2 (ChunksOk.cons lg00FullCk_q318_0_3
    (ChunksOk.cons lg00FullCk_q318_0_4 (ChunksOk.cons lg00FullCk_q318_0_5 (ChunksOk.cons
    lg00FullCk_q318_0_6 ChunksOk.nil)))))))

end KAM.LG00Cert
