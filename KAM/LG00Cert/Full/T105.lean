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
# LG00 Full stage, module 105 (generated)

Pieces: Gp112_0_0 (group), Cp112_0_0 (chunk), Cp112_0_1 (chunk), Cp112_0_2 (chunk), Cp112_0_3
  (chunk), Cp112_0_4 (chunk), Cp112_0_5 (chunk), Cp112_0_6 (chunk), Cp112_0_7 (chunk), Cp112_0_8
  (chunk), Hp112_0 (head), Rp112_0 (part), Cvp112_1 (decide).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00FullPg_p112_0_0 :
    groupOk lg00Cert.cfgFull [0, 743]
      ((lg00CkptFull.slotPair lg00Cert.weight 405).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 728).1.poly)
      0 [0, 1, 2] = true := by
  decide +kernel

theorem lg00FullCk_p112_0_0 :
    chunkOk lg00Cert.cfgFull lg00Cert.weight [0, 743] 0 114 0 lg00FullCh_p112_0_0 = true := by
  decide +kernel

theorem lg00FullCk_p112_0_1 :
    chunkOk lg00Cert.cfgFull lg00Cert.weight [0, 743] 0 114 1500 lg00FullCh_p112_0_1 = true := by
  decide +kernel

theorem lg00FullCk_p112_0_2 :
    chunkOk lg00Cert.cfgFull lg00Cert.weight [0, 743] 0 114 3000 lg00FullCh_p112_0_2 = true := by
  decide +kernel

theorem lg00FullCk_p112_0_3 :
    chunkOk lg00Cert.cfgFull lg00Cert.weight [0, 743] 0 114 4500 lg00FullCh_p112_0_3 = true := by
  decide +kernel

theorem lg00FullCk_p112_0_4 :
    chunkOk lg00Cert.cfgFull lg00Cert.weight [0, 743] 0 114 6000 lg00FullCh_p112_0_4 = true := by
  decide +kernel

theorem lg00FullCk_p112_0_5 :
    chunkOk lg00Cert.cfgFull lg00Cert.weight [0, 743] 0 114 7500 lg00FullCh_p112_0_5 = true := by
  decide +kernel

theorem lg00FullCk_p112_0_6 :
    chunkOk lg00Cert.cfgFull lg00Cert.weight [0, 743] 0 114 9000 lg00FullCh_p112_0_6 = true := by
  decide +kernel

theorem lg00FullCk_p112_0_7 :
    chunkOk lg00Cert.cfgFull lg00Cert.weight [0, 743] 0 114 10500 lg00FullCh_p112_0_7 = true := by
  decide +kernel

theorem lg00FullCk_p112_0_8 :
    chunkOk lg00Cert.cfgFull lg00Cert.weight [0, 743] 0 114 12000 lg00FullCh_p112_0_8 = true := by
  decide +kernel

theorem lg00FullHd_p112_0 :
    partHeadOk lg00Cert.cfgFull [0, 743]
      ((lg00CkptFull.slotPair lg00Cert.weight 405).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 728).1.poly)
      0 128 114 0 (chunksLen [lg00FullCh_p112_0_0, lg00FullCh_p112_0_1, lg00FullCh_p112_0_2,
        lg00FullCh_p112_0_3, lg00FullCh_p112_0_4, lg00FullCh_p112_0_5, lg00FullCh_p112_0_6,
        lg00FullCh_p112_0_7, lg00FullCh_p112_0_8]) = true := by
  decide +kernel

theorem lg00FullPrt_p112_0 :
    realPart lg00Cert.weight lg00Cert.cfgFull [0, 743]
      ((lg00CkptFull.slotPair lg00Cert.weight 405).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 728).1.poly)
      0 = some (chunksPart lg00Cert.weight 128 114 [lg00FullCh_p112_0_0, lg00FullCh_p112_0_1,
        lg00FullCh_p112_0_2, lg00FullCh_p112_0_3, lg00FullCh_p112_0_4, lg00FullCh_p112_0_5,
        lg00FullCh_p112_0_6, lg00FullCh_p112_0_7, lg00FullCh_p112_0_8]) :=
  realPart_of_chunks lg00FullHd_p112_0 (ChunksOk.cons lg00FullCk_p112_0_0 (ChunksOk.cons
    lg00FullCk_p112_0_1 (ChunksOk.cons lg00FullCk_p112_0_2 (ChunksOk.cons lg00FullCk_p112_0_3
    (ChunksOk.cons lg00FullCk_p112_0_4 (ChunksOk.cons lg00FullCk_p112_0_5 (ChunksOk.cons
    lg00FullCk_p112_0_6 (ChunksOk.cons lg00FullCk_p112_0_7 (ChunksOk.cons lg00FullCk_p112_0_8
    ChunksOk.nil)))))))))

theorem lg00FullCv_p112_1 :
    coverOk lg00Cert.cfgFull [0, 743] 1 [[0]] = true := by
  decide +kernel

end KAM.LG00Cert
