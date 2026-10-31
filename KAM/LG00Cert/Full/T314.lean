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
public import KAM.LG00Cert.Full.D10
public import KAM.LG00Cert.Full.T313
public import KAM.LG00Cert.Kernel.PlanSplit
public import KAM.LG00Cert.Kernel.SegFast
public import KAM.LG00Cert.Kernel.WitMemo
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Full stage, module 314 (generated)

Pieces: Cp211_0_3 (chunk), Cp211_0_4 (chunk), Cp211_0_5 (chunk), Cp211_0_6 (chunk), Hp211_0 (head),
  Rp211_0 (part), Cvp211_1 (decide).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00FullCk_p211_0_3 :
    chunkOk lg00Cert.cfgFull lg00Cert.weight [0, 1731] 0 96 4500 lg00FullCh_p211_0_3 = true := by
  decide +kernel

theorem lg00FullCk_p211_0_4 :
    chunkOk lg00Cert.cfgFull lg00Cert.weight [0, 1731] 0 96 6000 lg00FullCh_p211_0_4 = true := by
  decide +kernel

theorem lg00FullCk_p211_0_5 :
    chunkOk lg00Cert.cfgFull lg00Cert.weight [0, 1731] 0 96 7500 lg00FullCh_p211_0_5 = true := by
  decide +kernel

theorem lg00FullCk_p211_0_6 :
    chunkOk lg00Cert.cfgFull lg00Cert.weight [0, 1731] 0 96 9000 lg00FullCh_p211_0_6 = true := by
  decide +kernel

theorem lg00FullHd_p211_0 :
    partHeadOk lg00Cert.cfgFull [0, 1731]
      ((lg00CkptFull.slotPair lg00Cert.weight 1653).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 1725).1.poly)
      0 128 96 0 (chunksLen [lg00FullCh_p211_0_0, lg00FullCh_p211_0_1, lg00FullCh_p211_0_2,
        lg00FullCh_p211_0_3, lg00FullCh_p211_0_4, lg00FullCh_p211_0_5, lg00FullCh_p211_0_6]) = true
    := by
  decide +kernel

theorem lg00FullPrt_p211_0 :
    realPart lg00Cert.weight lg00Cert.cfgFull [0, 1731]
      ((lg00CkptFull.slotPair lg00Cert.weight 1653).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 1725).1.poly)
      0 = some (chunksPart lg00Cert.weight 128 96 [lg00FullCh_p211_0_0, lg00FullCh_p211_0_1,
        lg00FullCh_p211_0_2, lg00FullCh_p211_0_3, lg00FullCh_p211_0_4, lg00FullCh_p211_0_5,
        lg00FullCh_p211_0_6]) :=
  realPart_of_chunks lg00FullHd_p211_0 (ChunksOk.cons lg00FullCk_p211_0_0 (ChunksOk.cons
    lg00FullCk_p211_0_1 (ChunksOk.cons lg00FullCk_p211_0_2 (ChunksOk.cons lg00FullCk_p211_0_3
    (ChunksOk.cons lg00FullCk_p211_0_4 (ChunksOk.cons lg00FullCk_p211_0_5 (ChunksOk.cons
    lg00FullCk_p211_0_6 ChunksOk.nil)))))))

theorem lg00FullCv_p211_1 :
    coverOk lg00Cert.cfgFull [0, 1731] 1 [[0]] = true := by
  decide +kernel

end KAM.LG00Cert
