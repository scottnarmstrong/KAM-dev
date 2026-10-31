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
public import KAM.LG00Cert.Low.D13
public import KAM.LG00Cert.Low.T828
public import KAM.LG00Cert.Low.T829
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Low stage, module 830 (generated)

Pieces: Hi473_0 (head), Ri473_0 (part), Cvi473_1 (decide), Gi473_1_0 (group), Ri473_1 (part),
  Cvi473_2 (decide), Gi473_2_0 (group), Ri473_2 (part), Cvi473_3 (decide), Gi473_3_0 (group).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00LowHd_i473_0 :
    partHeadOk (lg00Cert.cfgLow.forWitness 2 1) [2]
      ((lg00Cert.wit.invWit.getD 1 ⟨[]⟩))
      ((lg00CkptLow.slotPair lg00Cert.weight 2772).1.poly)
      0 128 102 0 (chunksLen [lg00LowCh_i473_0_0, lg00LowCh_i473_0_1, lg00LowCh_i473_0_2,
        lg00LowCh_i473_0_3, lg00LowCh_i473_0_4, lg00LowCh_i473_0_5, lg00LowCh_i473_0_6]) = true
    := by
  decide +kernel

theorem lg00LowPrt_i473_0 :
    realPart lg00Cert.weight (lg00Cert.cfgLow.forWitness 2 1) [2]
      ((lg00Cert.wit.invWit.getD 1 ⟨[]⟩))
      ((lg00CkptLow.slotPair lg00Cert.weight 2772).1.poly)
      0 = some (chunksPart lg00Cert.weight 128 102 [lg00LowCh_i473_0_0, lg00LowCh_i473_0_1,
        lg00LowCh_i473_0_2, lg00LowCh_i473_0_3, lg00LowCh_i473_0_4, lg00LowCh_i473_0_5,
        lg00LowCh_i473_0_6]) :=
  realPart_of_chunks lg00LowHd_i473_0 (ChunksOk.cons lg00LowCk_i473_0_0 (ChunksOk.cons
    lg00LowCk_i473_0_1 (ChunksOk.cons lg00LowCk_i473_0_2 (ChunksOk.cons lg00LowCk_i473_0_3
    (ChunksOk.cons lg00LowCk_i473_0_4 (ChunksOk.cons lg00LowCk_i473_0_5 (ChunksOk.cons
    lg00LowCk_i473_0_6 ChunksOk.nil)))))))

theorem lg00LowCv_i473_1 :
    coverOk (lg00Cert.cfgLow.forWitness 2 1) [2] 1 [[0]] = true := by
  decide +kernel

theorem lg00LowPg_i473_1_0 :
    groupOk (lg00Cert.cfgLow.forWitness 2 1) [2]
      ((lg00Cert.wit.invWit.getD 1 ⟨[]⟩))
      ((lg00CkptLow.slotPair lg00Cert.weight 2772).1.poly)
      1 [0] = true := by
  decide +kernel

theorem lg00LowPrt_i473_1 :
    realPart lg00Cert.weight (lg00Cert.cfgLow.forWitness 2 1) [2]
      ((lg00Cert.wit.invWit.getD 1 ⟨[]⟩))
      ((lg00CkptLow.slotPair lg00Cert.weight 2772).1.poly)
      1 = some ([], 0) := by
  decide +kernel

theorem lg00LowCv_i473_2 :
    coverOk (lg00Cert.cfgLow.forWitness 2 1) [2] 2 [[0]] = true := by
  decide +kernel

theorem lg00LowPg_i473_2_0 :
    groupOk (lg00Cert.cfgLow.forWitness 2 1) [2]
      ((lg00Cert.wit.invWit.getD 1 ⟨[]⟩))
      ((lg00CkptLow.slotPair lg00Cert.weight 2772).1.poly)
      2 [0] = true := by
  decide +kernel

theorem lg00LowPrt_i473_2 :
    realPart lg00Cert.weight (lg00Cert.cfgLow.forWitness 2 1) [2]
      ((lg00Cert.wit.invWit.getD 1 ⟨[]⟩))
      ((lg00CkptLow.slotPair lg00Cert.weight 2772).1.poly)
      2 = some ([], 0) := by
  decide +kernel

theorem lg00LowCv_i473_3 :
    coverOk (lg00Cert.cfgLow.forWitness 2 1) [2] 3 [[0]] = true := by
  decide +kernel

theorem lg00LowPg_i473_3_0 :
    groupOk (lg00Cert.cfgLow.forWitness 2 1) [2]
      ((lg00Cert.wit.invWit.getD 1 ⟨[]⟩))
      ((lg00CkptLow.slotPair lg00Cert.weight 2772).1.poly)
      3 [0] = true := by
  decide +kernel

end KAM.LG00Cert
