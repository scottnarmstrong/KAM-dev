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
public import KAM.LG00Cert.Full.T494
public import KAM.LG00Cert.Kernel.PlanSplit
public import KAM.LG00Cert.Kernel.SegFast
public import KAM.LG00Cert.Kernel.WitMemo
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Full stage, module 495 (generated)

Pieces: Ci315_0_3 (chunk), Ci315_0_4 (chunk), Hi315_0 (head), Ri315_0 (part), Cvi315_1 (decide),
  Gi315_1_0 (group), Ri315_1 (part), Cvi315_2 (decide).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00FullCk_i315_0_3 :
    chunkOk (lg00Cert.cfgFull.forWitness 2 0) lg00Cert.weight [2] 0 84 4500 lg00FullCh_i315_0_3 =
      true := by
  decide +kernel

theorem lg00FullCk_i315_0_4 :
    chunkOk (lg00Cert.cfgFull.forWitness 2 0) lg00Cert.weight [2] 0 84 6000 lg00FullCh_i315_0_4 =
      true := by
  decide +kernel

theorem lg00FullHd_i315_0 :
    partHeadOk (lg00Cert.cfgFull.forWitness 2 0) [2]
      ((lg00Cert.wit.invWit.getD 0 ⟨[]⟩))
      ((lg00CkptFull.slotPair lg00Cert.weight 2745).1.poly)
      0 128 84 0 (chunksLen [lg00FullCh_i315_0_0, lg00FullCh_i315_0_1, lg00FullCh_i315_0_2,
        lg00FullCh_i315_0_3, lg00FullCh_i315_0_4]) = true := by
  decide +kernel

theorem lg00FullPrt_i315_0 :
    realPart lg00Cert.weight (lg00Cert.cfgFull.forWitness 2 0) [2]
      ((lg00Cert.wit.invWit.getD 0 ⟨[]⟩))
      ((lg00CkptFull.slotPair lg00Cert.weight 2745).1.poly)
      0 = some (chunksPart lg00Cert.weight 128 84 [lg00FullCh_i315_0_0, lg00FullCh_i315_0_1,
        lg00FullCh_i315_0_2, lg00FullCh_i315_0_3, lg00FullCh_i315_0_4]) :=
  realPart_of_chunks lg00FullHd_i315_0 (ChunksOk.cons lg00FullCk_i315_0_0 (ChunksOk.cons
    lg00FullCk_i315_0_1 (ChunksOk.cons lg00FullCk_i315_0_2 (ChunksOk.cons lg00FullCk_i315_0_3
    (ChunksOk.cons lg00FullCk_i315_0_4 ChunksOk.nil)))))

theorem lg00FullCv_i315_1 :
    coverOk (lg00Cert.cfgFull.forWitness 2 0) [2] 1 [[0]] = true := by
  decide +kernel

theorem lg00FullPg_i315_1_0 :
    groupOk (lg00Cert.cfgFull.forWitness 2 0) [2]
      ((lg00Cert.wit.invWit.getD 0 ⟨[]⟩))
      ((lg00CkptFull.slotPair lg00Cert.weight 2745).1.poly)
      1 [0] = true := by
  decide +kernel

theorem lg00FullPrt_i315_1 :
    realPart lg00Cert.weight (lg00Cert.cfgFull.forWitness 2 0) [2]
      ((lg00Cert.wit.invWit.getD 0 ⟨[]⟩))
      ((lg00CkptFull.slotPair lg00Cert.weight 2745).1.poly)
      1 = some ([], 0) := by
  decide +kernel

theorem lg00FullCv_i315_2 :
    coverOk (lg00Cert.cfgFull.forWitness 2 0) [2] 2 [[0]] = true := by
  decide +kernel

end KAM.LG00Cert
