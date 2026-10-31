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
public import KAM.LG00Cert.Full.D11
public import KAM.LG00Cert.Full.T402
public import KAM.LG00Cert.Full.T403
public import KAM.LG00Cert.Kernel.PlanSplit
public import KAM.LG00Cert.Kernel.SegFast
public import KAM.LG00Cert.Kernel.WitMemo
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Full stage, module 404 (generated)

Pieces: Cp277_0_7 (chunk), Cp277_0_8 (chunk), Hp277_0 (head), Rp277_0 (part), Cvp277_1 (decide),
  Gp277_1_0 (group), Rp277_1 (part), Cvp277_2 (decide), Gp277_2_0 (group).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00FullCk_p277_0_7 :
    chunkOk lg00Cert.cfgFull lg00Cert.weight [0, 2428] 0 112 10500 lg00FullCh_p277_0_7 = true := by
  decide +kernel

theorem lg00FullCk_p277_0_8 :
    chunkOk lg00Cert.cfgFull lg00Cert.weight [0, 2428] 0 112 12000 lg00FullCh_p277_0_8 = true := by
  decide +kernel

theorem lg00FullHd_p277_0 :
    partHeadOk lg00Cert.cfgFull [0, 2428]
      ((lg00CkptFull.slotPair lg00Cert.weight 1777).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 2413).1.poly)
      0 128 112 0 (chunksLen [lg00FullCh_p277_0_0, lg00FullCh_p277_0_1, lg00FullCh_p277_0_2,
        lg00FullCh_p277_0_3, lg00FullCh_p277_0_4, lg00FullCh_p277_0_5, lg00FullCh_p277_0_6,
        lg00FullCh_p277_0_7, lg00FullCh_p277_0_8]) = true := by
  decide +kernel

theorem lg00FullPrt_p277_0 :
    realPart lg00Cert.weight lg00Cert.cfgFull [0, 2428]
      ((lg00CkptFull.slotPair lg00Cert.weight 1777).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 2413).1.poly)
      0 = some (chunksPart lg00Cert.weight 128 112 [lg00FullCh_p277_0_0, lg00FullCh_p277_0_1,
        lg00FullCh_p277_0_2, lg00FullCh_p277_0_3, lg00FullCh_p277_0_4, lg00FullCh_p277_0_5,
        lg00FullCh_p277_0_6, lg00FullCh_p277_0_7, lg00FullCh_p277_0_8]) :=
  realPart_of_chunks lg00FullHd_p277_0 (ChunksOk.cons lg00FullCk_p277_0_0 (ChunksOk.cons
    lg00FullCk_p277_0_1 (ChunksOk.cons lg00FullCk_p277_0_2 (ChunksOk.cons lg00FullCk_p277_0_3
    (ChunksOk.cons lg00FullCk_p277_0_4 (ChunksOk.cons lg00FullCk_p277_0_5 (ChunksOk.cons
    lg00FullCk_p277_0_6 (ChunksOk.cons lg00FullCk_p277_0_7 (ChunksOk.cons lg00FullCk_p277_0_8
    ChunksOk.nil)))))))))

theorem lg00FullCv_p277_1 :
    coverOk lg00Cert.cfgFull [0, 2428] 1 [[0]] = true := by
  decide +kernel

theorem lg00FullPg_p277_1_0 :
    groupOk lg00Cert.cfgFull [0, 2428]
      ((lg00CkptFull.slotPair lg00Cert.weight 1777).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 2413).1.poly)
      1 [0] = true := by
  decide +kernel

theorem lg00FullPrt_p277_1 :
    realPart lg00Cert.weight lg00Cert.cfgFull [0, 2428]
      ((lg00CkptFull.slotPair lg00Cert.weight 1777).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 2413).1.poly)
      1 = some ([], 0) := by
  decide +kernel

theorem lg00FullCv_p277_2 :
    coverOk lg00Cert.cfgFull [0, 2428] 2 [[0]] = true := by
  decide +kernel

theorem lg00FullPg_p277_2_0 :
    groupOk lg00Cert.cfgFull [0, 2428]
      ((lg00CkptFull.slotPair lg00Cert.weight 1777).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 2413).1.poly)
      2 [0] = true := by
  decide +kernel

end KAM.LG00Cert
