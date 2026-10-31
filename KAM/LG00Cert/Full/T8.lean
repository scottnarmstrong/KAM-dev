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
public import KAM.LG00Cert.Full.D0
public import KAM.LG00Cert.Full.T7
public import KAM.LG00Cert.Kernel.PlanSplit
public import KAM.LG00Cert.Kernel.SegFast
public import KAM.LG00Cert.Kernel.WitMemo
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Full stage, module 8 (generated)

Pieces: Cp7_0_3 (chunk), Cp7_0_4 (chunk), Cp7_0_5 (chunk), Cp7_0_6 (chunk), Hp7_0 (head), Rp7_0
  (part), Cvp7_1 (decide), Gp7_1_0 (group), Rp7_1 (part), Cvp7_2 (decide), Gp7_2_0 (group), Rp7_2
  (part), Cvp7_3 (decide), Gp7_3_0 (group), Rp7_3 (part), Sv7 (decide).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00FullCk_p7_0_3 :
    chunkOk lg00Cert.cfgFull lg00Cert.weight [0, 45] 0 101 4500 lg00FullCh_p7_0_3 = true := by
  decide +kernel

theorem lg00FullCk_p7_0_4 :
    chunkOk lg00Cert.cfgFull lg00Cert.weight [0, 45] 0 101 6000 lg00FullCh_p7_0_4 = true := by
  decide +kernel

theorem lg00FullCk_p7_0_5 :
    chunkOk lg00Cert.cfgFull lg00Cert.weight [0, 45] 0 101 7500 lg00FullCh_p7_0_5 = true := by
  decide +kernel

theorem lg00FullCk_p7_0_6 :
    chunkOk lg00Cert.cfgFull lg00Cert.weight [0, 45] 0 101 9000 lg00FullCh_p7_0_6 = true := by
  decide +kernel

theorem lg00FullHd_p7_0 :
    partHeadOk lg00Cert.cfgFull [0, 45]
      ((lg00CkptFull.slotPair lg00Cert.weight 9).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 44).1.poly)
      0 128 101 0 (chunksLen [lg00FullCh_p7_0_0, lg00FullCh_p7_0_1, lg00FullCh_p7_0_2,
        lg00FullCh_p7_0_3, lg00FullCh_p7_0_4, lg00FullCh_p7_0_5, lg00FullCh_p7_0_6]) = true := by
  decide +kernel

theorem lg00FullPrt_p7_0 :
    realPart lg00Cert.weight lg00Cert.cfgFull [0, 45]
      ((lg00CkptFull.slotPair lg00Cert.weight 9).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 44).1.poly)
      0 = some (chunksPart lg00Cert.weight 128 101 [lg00FullCh_p7_0_0, lg00FullCh_p7_0_1,
        lg00FullCh_p7_0_2, lg00FullCh_p7_0_3, lg00FullCh_p7_0_4, lg00FullCh_p7_0_5,
        lg00FullCh_p7_0_6]) :=
  realPart_of_chunks lg00FullHd_p7_0 (ChunksOk.cons lg00FullCk_p7_0_0 (ChunksOk.cons
    lg00FullCk_p7_0_1 (ChunksOk.cons lg00FullCk_p7_0_2 (ChunksOk.cons lg00FullCk_p7_0_3
    (ChunksOk.cons lg00FullCk_p7_0_4 (ChunksOk.cons lg00FullCk_p7_0_5 (ChunksOk.cons
    lg00FullCk_p7_0_6 ChunksOk.nil)))))))

theorem lg00FullCv_p7_1 :
    coverOk lg00Cert.cfgFull [0, 45] 1 [[0]] = true := by
  decide +kernel

theorem lg00FullPg_p7_1_0 :
    groupOk lg00Cert.cfgFull [0, 45]
      ((lg00CkptFull.slotPair lg00Cert.weight 9).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 44).1.poly)
      1 [0] = true := by
  decide +kernel

theorem lg00FullPrt_p7_1 :
    realPart lg00Cert.weight lg00Cert.cfgFull [0, 45]
      ((lg00CkptFull.slotPair lg00Cert.weight 9).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 44).1.poly)
      1 = some ([], 0) := by
  decide +kernel

theorem lg00FullCv_p7_2 :
    coverOk lg00Cert.cfgFull [0, 45] 2 [[0]] = true := by
  decide +kernel

theorem lg00FullPg_p7_2_0 :
    groupOk lg00Cert.cfgFull [0, 45]
      ((lg00CkptFull.slotPair lg00Cert.weight 9).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 44).1.poly)
      2 [0] = true := by
  decide +kernel

theorem lg00FullPrt_p7_2 :
    realPart lg00Cert.weight lg00Cert.cfgFull [0, 45]
      ((lg00CkptFull.slotPair lg00Cert.weight 9).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 44).1.poly)
      2 = some ([], 0) := by
  decide +kernel

theorem lg00FullCv_p7_3 :
    coverOk lg00Cert.cfgFull [0, 45] 3 [[0]] = true := by
  decide +kernel

theorem lg00FullPg_p7_3_0 :
    groupOk lg00Cert.cfgFull [0, 45]
      ((lg00CkptFull.slotPair lg00Cert.weight 9).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 44).1.poly)
      3 [0] = true := by
  decide +kernel

theorem lg00FullPrt_p7_3 :
    realPart lg00Cert.weight lg00Cert.cfgFull [0, 45]
      ((lg00CkptFull.slotPair lg00Cert.weight 9).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 44).1.poly)
      3 = some ([], 0) := by
  decide +kernel

theorem lg00FullSv_7 :
    partsSegOk lg00CkptFull lg00Jet.prog.ops lg00Cert.weight lg00Cert.cfgFull 7 9 44 ![(chunksPart
      lg00Cert.weight 128 101 [lg00FullCh_p7_0_0, lg00FullCh_p7_0_1, lg00FullCh_p7_0_2,
      lg00FullCh_p7_0_3, lg00FullCh_p7_0_4, lg00FullCh_p7_0_5, lg00FullCh_p7_0_6]), ([], 0), ([],
      0), ([], 0)] = true := by
  decide +kernel

end KAM.LG00Cert
