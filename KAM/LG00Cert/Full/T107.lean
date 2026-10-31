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
public import KAM.LG00Cert.Full.D5
public import KAM.LG00Cert.Kernel.PlanSplit
public import KAM.LG00Cert.Kernel.SegFast
public import KAM.LG00Cert.Kernel.WitMemo
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Full stage, module 107 (generated)

Pieces: Cvp113_2 (decide), Gp113_2_0 (group), Cp113_2_0 (chunk), Cp113_2_1 (chunk), Cp113_2_2
  (chunk), Cp113_2_3 (chunk), Cp113_2_4 (chunk), Cp113_2_5 (chunk), Cp113_2_6 (chunk), Cp113_2_7
  (chunk), Cp113_2_8 (chunk), Hp113_2 (head), Rp113_2 (part), Cvp113_3 (decide).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00FullCv_p113_2 :
    coverOk lg00Cert.cfgFull [0, 744] 2 [[0, 1, 2]] = true := by
  decide +kernel

theorem lg00FullPg_p113_2_0 :
    groupOk lg00Cert.cfgFull [0, 744]
      ((lg00CkptFull.slotPair lg00Cert.weight 405).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 729).1.poly)
      2 [0, 1, 2] = true := by
  decide +kernel

theorem lg00FullCk_p113_2_0 :
    chunkOk lg00Cert.cfgFull lg00Cert.weight [0, 744] 2 114 0 lg00FullCh_p113_2_0 = true := by
  decide +kernel

theorem lg00FullCk_p113_2_1 :
    chunkOk lg00Cert.cfgFull lg00Cert.weight [0, 744] 2 114 1500 lg00FullCh_p113_2_1 = true := by
  decide +kernel

theorem lg00FullCk_p113_2_2 :
    chunkOk lg00Cert.cfgFull lg00Cert.weight [0, 744] 2 114 3000 lg00FullCh_p113_2_2 = true := by
  decide +kernel

theorem lg00FullCk_p113_2_3 :
    chunkOk lg00Cert.cfgFull lg00Cert.weight [0, 744] 2 114 4500 lg00FullCh_p113_2_3 = true := by
  decide +kernel

theorem lg00FullCk_p113_2_4 :
    chunkOk lg00Cert.cfgFull lg00Cert.weight [0, 744] 2 114 6000 lg00FullCh_p113_2_4 = true := by
  decide +kernel

theorem lg00FullCk_p113_2_5 :
    chunkOk lg00Cert.cfgFull lg00Cert.weight [0, 744] 2 114 7500 lg00FullCh_p113_2_5 = true := by
  decide +kernel

theorem lg00FullCk_p113_2_6 :
    chunkOk lg00Cert.cfgFull lg00Cert.weight [0, 744] 2 114 9000 lg00FullCh_p113_2_6 = true := by
  decide +kernel

theorem lg00FullCk_p113_2_7 :
    chunkOk lg00Cert.cfgFull lg00Cert.weight [0, 744] 2 114 10500 lg00FullCh_p113_2_7 = true := by
  decide +kernel

theorem lg00FullCk_p113_2_8 :
    chunkOk lg00Cert.cfgFull lg00Cert.weight [0, 744] 2 114 12000 lg00FullCh_p113_2_8 = true := by
  decide +kernel

theorem lg00FullHd_p113_2 :
    partHeadOk lg00Cert.cfgFull [0, 744]
      ((lg00CkptFull.slotPair lg00Cert.weight 405).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 729).1.poly)
      2 128 114 0 (chunksLen [lg00FullCh_p113_2_0, lg00FullCh_p113_2_1, lg00FullCh_p113_2_2,
        lg00FullCh_p113_2_3, lg00FullCh_p113_2_4, lg00FullCh_p113_2_5, lg00FullCh_p113_2_6,
        lg00FullCh_p113_2_7, lg00FullCh_p113_2_8]) = true := by
  decide +kernel

theorem lg00FullPrt_p113_2 :
    realPart lg00Cert.weight lg00Cert.cfgFull [0, 744]
      ((lg00CkptFull.slotPair lg00Cert.weight 405).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 729).1.poly)
      2 = some (chunksPart lg00Cert.weight 128 114 [lg00FullCh_p113_2_0, lg00FullCh_p113_2_1,
        lg00FullCh_p113_2_2, lg00FullCh_p113_2_3, lg00FullCh_p113_2_4, lg00FullCh_p113_2_5,
        lg00FullCh_p113_2_6, lg00FullCh_p113_2_7, lg00FullCh_p113_2_8]) :=
  realPart_of_chunks lg00FullHd_p113_2 (ChunksOk.cons lg00FullCk_p113_2_0 (ChunksOk.cons
    lg00FullCk_p113_2_1 (ChunksOk.cons lg00FullCk_p113_2_2 (ChunksOk.cons lg00FullCk_p113_2_3
    (ChunksOk.cons lg00FullCk_p113_2_4 (ChunksOk.cons lg00FullCk_p113_2_5 (ChunksOk.cons
    lg00FullCk_p113_2_6 (ChunksOk.cons lg00FullCk_p113_2_7 (ChunksOk.cons lg00FullCk_p113_2_8
    ChunksOk.nil)))))))))

theorem lg00FullCv_p113_3 :
    coverOk lg00Cert.cfgFull [0, 744] 3 [[0]] = true := by
  decide +kernel

end KAM.LG00Cert
