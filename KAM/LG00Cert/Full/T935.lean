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
public import KAM.LG00Cert.Full.D22
public import KAM.LG00Cert.Full.D23
public import KAM.LG00Cert.Full.T933
public import KAM.LG00Cert.Full.T934
public import KAM.LG00Cert.Kernel.PlanSplit
public import KAM.LG00Cert.Kernel.SegFast
public import KAM.LG00Cert.Kernel.WitMemo
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Full stage, module 935 (generated)

Pieces: Cp583_0_7 (chunk), Hp583_0 (head), Rp583_0 (part), Cvp583_1 (decide), Gp583_1_0 (group),
  Rp583_1 (part), Cvp583_2 (decide), Gp583_2_0 (group), Rp583_2 (part), Cvp583_3 (decide).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00FullCk_p583_0_7 :
    chunkOk lg00Cert.cfgFull lg00Cert.weight [0, 6232] 0 107 10500 lg00FullCh_p583_0_7 = true := by
  decide +kernel

theorem lg00FullHd_p583_0 :
    partHeadOk lg00Cert.cfgFull [0, 6232]
      ((lg00CkptFull.slotPair lg00Cert.weight 5152).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 6213).1.poly)
      0 128 107 0 (chunksLen [lg00FullCh_p583_0_0, lg00FullCh_p583_0_1, lg00FullCh_p583_0_2,
        lg00FullCh_p583_0_3, lg00FullCh_p583_0_4, lg00FullCh_p583_0_5, lg00FullCh_p583_0_6,
        lg00FullCh_p583_0_7]) = true := by
  decide +kernel

theorem lg00FullPrt_p583_0 :
    realPart lg00Cert.weight lg00Cert.cfgFull [0, 6232]
      ((lg00CkptFull.slotPair lg00Cert.weight 5152).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 6213).1.poly)
      0 = some (chunksPart lg00Cert.weight 128 107 [lg00FullCh_p583_0_0, lg00FullCh_p583_0_1,
        lg00FullCh_p583_0_2, lg00FullCh_p583_0_3, lg00FullCh_p583_0_4, lg00FullCh_p583_0_5,
        lg00FullCh_p583_0_6, lg00FullCh_p583_0_7]) :=
  realPart_of_chunks lg00FullHd_p583_0 (ChunksOk.cons lg00FullCk_p583_0_0 (ChunksOk.cons
    lg00FullCk_p583_0_1 (ChunksOk.cons lg00FullCk_p583_0_2 (ChunksOk.cons lg00FullCk_p583_0_3
    (ChunksOk.cons lg00FullCk_p583_0_4 (ChunksOk.cons lg00FullCk_p583_0_5 (ChunksOk.cons
    lg00FullCk_p583_0_6 (ChunksOk.cons lg00FullCk_p583_0_7 ChunksOk.nil))))))))

theorem lg00FullCv_p583_1 :
    coverOk lg00Cert.cfgFull [0, 6232] 1 [[0]] = true := by
  decide +kernel

theorem lg00FullPg_p583_1_0 :
    groupOk lg00Cert.cfgFull [0, 6232]
      ((lg00CkptFull.slotPair lg00Cert.weight 5152).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 6213).1.poly)
      1 [0] = true := by
  decide +kernel

theorem lg00FullPrt_p583_1 :
    realPart lg00Cert.weight lg00Cert.cfgFull [0, 6232]
      ((lg00CkptFull.slotPair lg00Cert.weight 5152).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 6213).1.poly)
      1 = some ([], 0) := by
  decide +kernel

theorem lg00FullCv_p583_2 :
    coverOk lg00Cert.cfgFull [0, 6232] 2 [[0]] = true := by
  decide +kernel

theorem lg00FullPg_p583_2_0 :
    groupOk lg00Cert.cfgFull [0, 6232]
      ((lg00CkptFull.slotPair lg00Cert.weight 5152).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 6213).1.poly)
      2 [0] = true := by
  decide +kernel

theorem lg00FullPrt_p583_2 :
    realPart lg00Cert.weight lg00Cert.cfgFull [0, 6232]
      ((lg00CkptFull.slotPair lg00Cert.weight 5152).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 6213).1.poly)
      2 = some ([], 0) := by
  decide +kernel

theorem lg00FullCv_p583_3 :
    coverOk lg00Cert.cfgFull [0, 6232] 3 [[0]] = true := by
  decide +kernel

end KAM.LG00Cert
