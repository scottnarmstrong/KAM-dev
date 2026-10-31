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
public import KAM.LG00Cert.Full.T505
public import KAM.LG00Cert.Full.T506
public import KAM.LG00Cert.Kernel.PlanSplit
public import KAM.LG00Cert.Kernel.SegFast
public import KAM.LG00Cert.Kernel.WitMemo
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Full stage, module 507 (generated)

Pieces: Hi319_0 (head), Ri319_0 (part), Cvi319_1 (decide), Gi319_1_0 (group), Ri319_1 (part),
  Cvi319_2 (decide), Gi319_2_0 (group), Ri319_2 (part), Cvi319_3 (decide), Gi319_3_0 (group).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00FullHd_i319_0 :
    partHeadOk (lg00Cert.cfgFull.forWitness 2 1) [2]
      ((lg00Cert.wit.invWit.getD 1 ⟨[]⟩))
      ((lg00CkptFull.slotPair lg00Cert.weight 2772).1.poly)
      0 128 102 0 (chunksLen [lg00FullCh_i319_0_0, lg00FullCh_i319_0_1, lg00FullCh_i319_0_2,
        lg00FullCh_i319_0_3, lg00FullCh_i319_0_4, lg00FullCh_i319_0_5, lg00FullCh_i319_0_6]) = true
    := by
  decide +kernel

theorem lg00FullPrt_i319_0 :
    realPart lg00Cert.weight (lg00Cert.cfgFull.forWitness 2 1) [2]
      ((lg00Cert.wit.invWit.getD 1 ⟨[]⟩))
      ((lg00CkptFull.slotPair lg00Cert.weight 2772).1.poly)
      0 = some (chunksPart lg00Cert.weight 128 102 [lg00FullCh_i319_0_0, lg00FullCh_i319_0_1,
        lg00FullCh_i319_0_2, lg00FullCh_i319_0_3, lg00FullCh_i319_0_4, lg00FullCh_i319_0_5,
        lg00FullCh_i319_0_6]) :=
  realPart_of_chunks lg00FullHd_i319_0 (ChunksOk.cons lg00FullCk_i319_0_0 (ChunksOk.cons
    lg00FullCk_i319_0_1 (ChunksOk.cons lg00FullCk_i319_0_2 (ChunksOk.cons lg00FullCk_i319_0_3
    (ChunksOk.cons lg00FullCk_i319_0_4 (ChunksOk.cons lg00FullCk_i319_0_5 (ChunksOk.cons
    lg00FullCk_i319_0_6 ChunksOk.nil)))))))

theorem lg00FullCv_i319_1 :
    coverOk (lg00Cert.cfgFull.forWitness 2 1) [2] 1 [[0]] = true := by
  decide +kernel

theorem lg00FullPg_i319_1_0 :
    groupOk (lg00Cert.cfgFull.forWitness 2 1) [2]
      ((lg00Cert.wit.invWit.getD 1 ⟨[]⟩))
      ((lg00CkptFull.slotPair lg00Cert.weight 2772).1.poly)
      1 [0] = true := by
  decide +kernel

theorem lg00FullPrt_i319_1 :
    realPart lg00Cert.weight (lg00Cert.cfgFull.forWitness 2 1) [2]
      ((lg00Cert.wit.invWit.getD 1 ⟨[]⟩))
      ((lg00CkptFull.slotPair lg00Cert.weight 2772).1.poly)
      1 = some ([], 0) := by
  decide +kernel

theorem lg00FullCv_i319_2 :
    coverOk (lg00Cert.cfgFull.forWitness 2 1) [2] 2 [[0]] = true := by
  decide +kernel

theorem lg00FullPg_i319_2_0 :
    groupOk (lg00Cert.cfgFull.forWitness 2 1) [2]
      ((lg00Cert.wit.invWit.getD 1 ⟨[]⟩))
      ((lg00CkptFull.slotPair lg00Cert.weight 2772).1.poly)
      2 [0] = true := by
  decide +kernel

theorem lg00FullPrt_i319_2 :
    realPart lg00Cert.weight (lg00Cert.cfgFull.forWitness 2 1) [2]
      ((lg00Cert.wit.invWit.getD 1 ⟨[]⟩))
      ((lg00CkptFull.slotPair lg00Cert.weight 2772).1.poly)
      2 = some ([], 0) := by
  decide +kernel

theorem lg00FullCv_i319_3 :
    coverOk (lg00Cert.cfgFull.forWitness 2 1) [2] 3 [[0]] = true := by
  decide +kernel

theorem lg00FullPg_i319_3_0 :
    groupOk (lg00Cert.cfgFull.forWitness 2 1) [2]
      ((lg00Cert.wit.invWit.getD 1 ⟨[]⟩))
      ((lg00CkptFull.slotPair lg00Cert.weight 2772).1.poly)
      3 [0] = true := by
  decide +kernel

end KAM.LG00Cert
