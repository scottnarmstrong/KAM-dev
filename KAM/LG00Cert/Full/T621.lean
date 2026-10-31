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
public import KAM.LG00Cert.Full.D16
public import KAM.LG00Cert.Full.D17
public import KAM.LG00Cert.Full.T619
public import KAM.LG00Cert.Full.T620
public import KAM.LG00Cert.Kernel.PlanSplit
public import KAM.LG00Cert.Kernel.SegFast
public import KAM.LG00Cert.Kernel.WitMemo
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Full stage, module 621 (generated)

Pieces: Hp386_0 (head), Rp386_0 (part), Cvp386_1 (decide), Gp386_1_0 (group), Rp386_1 (part),
  Cvp386_2 (decide), Gp386_2_0 (group), Rp386_2 (part), Cvp386_3 (decide), Gp386_3_0 (group).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00FullHd_p386_0 :
    partHeadOk lg00Cert.cfgFull [0, 3617]
      ((lg00CkptFull.slotPair lg00Cert.weight 3087).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 3602).1.poly)
      0 128 105 0 (chunksLen [lg00FullCh_p386_0_0, lg00FullCh_p386_0_1, lg00FullCh_p386_0_2,
        lg00FullCh_p386_0_3, lg00FullCh_p386_0_4, lg00FullCh_p386_0_5, lg00FullCh_p386_0_6,
        lg00FullCh_p386_0_7]) = true := by
  decide +kernel

theorem lg00FullPrt_p386_0 :
    realPart lg00Cert.weight lg00Cert.cfgFull [0, 3617]
      ((lg00CkptFull.slotPair lg00Cert.weight 3087).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 3602).1.poly)
      0 = some (chunksPart lg00Cert.weight 128 105 [lg00FullCh_p386_0_0, lg00FullCh_p386_0_1,
        lg00FullCh_p386_0_2, lg00FullCh_p386_0_3, lg00FullCh_p386_0_4, lg00FullCh_p386_0_5,
        lg00FullCh_p386_0_6, lg00FullCh_p386_0_7]) :=
  realPart_of_chunks lg00FullHd_p386_0 (ChunksOk.cons lg00FullCk_p386_0_0 (ChunksOk.cons
    lg00FullCk_p386_0_1 (ChunksOk.cons lg00FullCk_p386_0_2 (ChunksOk.cons lg00FullCk_p386_0_3
    (ChunksOk.cons lg00FullCk_p386_0_4 (ChunksOk.cons lg00FullCk_p386_0_5 (ChunksOk.cons
    lg00FullCk_p386_0_6 (ChunksOk.cons lg00FullCk_p386_0_7 ChunksOk.nil))))))))

theorem lg00FullCv_p386_1 :
    coverOk lg00Cert.cfgFull [0, 3617] 1 [[0]] = true := by
  decide +kernel

theorem lg00FullPg_p386_1_0 :
    groupOk lg00Cert.cfgFull [0, 3617]
      ((lg00CkptFull.slotPair lg00Cert.weight 3087).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 3602).1.poly)
      1 [0] = true := by
  decide +kernel

theorem lg00FullPrt_p386_1 :
    realPart lg00Cert.weight lg00Cert.cfgFull [0, 3617]
      ((lg00CkptFull.slotPair lg00Cert.weight 3087).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 3602).1.poly)
      1 = some ([], 0) := by
  decide +kernel

theorem lg00FullCv_p386_2 :
    coverOk lg00Cert.cfgFull [0, 3617] 2 [[0]] = true := by
  decide +kernel

theorem lg00FullPg_p386_2_0 :
    groupOk lg00Cert.cfgFull [0, 3617]
      ((lg00CkptFull.slotPair lg00Cert.weight 3087).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 3602).1.poly)
      2 [0] = true := by
  decide +kernel

theorem lg00FullPrt_p386_2 :
    realPart lg00Cert.weight lg00Cert.cfgFull [0, 3617]
      ((lg00CkptFull.slotPair lg00Cert.weight 3087).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 3602).1.poly)
      2 = some ([], 0) := by
  decide +kernel

theorem lg00FullCv_p386_3 :
    coverOk lg00Cert.cfgFull [0, 3617] 3 [[0]] = true := by
  decide +kernel

theorem lg00FullPg_p386_3_0 :
    groupOk lg00Cert.cfgFull [0, 3617]
      ((lg00CkptFull.slotPair lg00Cert.weight 3087).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 3602).1.poly)
      3 [0] = true := by
  decide +kernel

end KAM.LG00Cert
