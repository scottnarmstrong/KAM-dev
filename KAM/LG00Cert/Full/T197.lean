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
public import KAM.LG00Cert.Full.D3
public import KAM.LG00Cert.Full.T195
public import KAM.LG00Cert.Full.T196
public import KAM.LG00Cert.Kernel.PlanSplit
public import KAM.LG00Cert.Kernel.SegFast
public import KAM.LG00Cert.Kernel.WitMemo
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Full stage, module 197 (generated)

Pieces: Cp63_2_8 (chunk), Hp63_2 (head), Rp63_2 (part), Cvp63_3 (decide), Gp63_3_0 (group), Rp63_3
  (part).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00FullCk_p63_2_8 :
    chunkOk lg00Cert.cfgFull lg00Cert.weight [0, 310] 2 116 12000 lg00FullCh_p63_2_8 = true := by
  decide +kernel

theorem lg00FullHd_p63_2 :
    partHeadOk lg00Cert.cfgFull [0, 310]
      ((lg00CkptFull.slotPair lg00Cert.weight 186).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 306).1.poly)
      2 128 116 0 (chunksLen [lg00FullCh_p63_2_0, lg00FullCh_p63_2_1, lg00FullCh_p63_2_2,
        lg00FullCh_p63_2_3, lg00FullCh_p63_2_4, lg00FullCh_p63_2_5, lg00FullCh_p63_2_6,
        lg00FullCh_p63_2_7, lg00FullCh_p63_2_8]) = true := by
  decide +kernel

theorem lg00FullPrt_p63_2 :
    realPart lg00Cert.weight lg00Cert.cfgFull [0, 310]
      ((lg00CkptFull.slotPair lg00Cert.weight 186).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 306).1.poly)
      2 = some (chunksPart lg00Cert.weight 128 116 [lg00FullCh_p63_2_0, lg00FullCh_p63_2_1,
        lg00FullCh_p63_2_2, lg00FullCh_p63_2_3, lg00FullCh_p63_2_4, lg00FullCh_p63_2_5,
        lg00FullCh_p63_2_6, lg00FullCh_p63_2_7, lg00FullCh_p63_2_8]) :=
  realPart_of_chunks lg00FullHd_p63_2 (ChunksOk.cons lg00FullCk_p63_2_0 (ChunksOk.cons
    lg00FullCk_p63_2_1 (ChunksOk.cons lg00FullCk_p63_2_2 (ChunksOk.cons lg00FullCk_p63_2_3
    (ChunksOk.cons lg00FullCk_p63_2_4 (ChunksOk.cons lg00FullCk_p63_2_5 (ChunksOk.cons
    lg00FullCk_p63_2_6 (ChunksOk.cons lg00FullCk_p63_2_7 (ChunksOk.cons lg00FullCk_p63_2_8
    ChunksOk.nil)))))))))

theorem lg00FullCv_p63_3 :
    coverOk lg00Cert.cfgFull [0, 310] 3 [[0]] = true := by
  decide +kernel

theorem lg00FullPg_p63_3_0 :
    groupOk lg00Cert.cfgFull [0, 310]
      ((lg00CkptFull.slotPair lg00Cert.weight 186).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 306).1.poly)
      3 [0] = true := by
  decide +kernel

theorem lg00FullPrt_p63_3 :
    realPart lg00Cert.weight lg00Cert.cfgFull [0, 310]
      ((lg00CkptFull.slotPair lg00Cert.weight 186).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 306).1.poly)
      3 = some ([], 0) := by
  decide +kernel

end KAM.LG00Cert
