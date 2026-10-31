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
public import KAM.LG00Cert.Full.T915
public import KAM.LG00Cert.Full.T916
public import KAM.LG00Cert.Kernel.PlanSplit
public import KAM.LG00Cert.Kernel.SegFast
public import KAM.LG00Cert.Kernel.WitMemo
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Full stage, module 917 (generated)

Pieces: Cp580_2_6 (chunk), Cp580_2_7 (chunk), Cp580_2_8 (chunk), Cp580_2_9 (chunk), Hp580_2 (head),
  Rp580_2 (part), Cvp580_3 (decide).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00FullCk_p580_2_6 :
    chunkOk lg00Cert.cfgFull lg00Cert.weight [0, 6229] 2 118 9000 lg00FullCh_p580_2_6 = true := by
  decide +kernel

theorem lg00FullCk_p580_2_7 :
    chunkOk lg00Cert.cfgFull lg00Cert.weight [0, 6229] 2 118 10500 lg00FullCh_p580_2_7 = true := by
  decide +kernel

theorem lg00FullCk_p580_2_8 :
    chunkOk lg00Cert.cfgFull lg00Cert.weight [0, 6229] 2 118 12000 lg00FullCh_p580_2_8 = true := by
  decide +kernel

theorem lg00FullCk_p580_2_9 :
    chunkOk lg00Cert.cfgFull lg00Cert.weight [0, 6229] 2 118 13500 lg00FullCh_p580_2_9 = true := by
  decide +kernel

theorem lg00FullHd_p580_2 :
    partHeadOk lg00Cert.cfgFull [0, 6229]
      ((lg00CkptFull.slotPair lg00Cert.weight 5150).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 6214).1.poly)
      2 128 118 0 (chunksLen [lg00FullCh_p580_2_0, lg00FullCh_p580_2_1, lg00FullCh_p580_2_2,
        lg00FullCh_p580_2_3, lg00FullCh_p580_2_4, lg00FullCh_p580_2_5, lg00FullCh_p580_2_6,
        lg00FullCh_p580_2_7, lg00FullCh_p580_2_8, lg00FullCh_p580_2_9]) = true := by
  decide +kernel

theorem lg00FullPrt_p580_2 :
    realPart lg00Cert.weight lg00Cert.cfgFull [0, 6229]
      ((lg00CkptFull.slotPair lg00Cert.weight 5150).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 6214).1.poly)
      2 = some (chunksPart lg00Cert.weight 128 118 [lg00FullCh_p580_2_0, lg00FullCh_p580_2_1,
        lg00FullCh_p580_2_2, lg00FullCh_p580_2_3, lg00FullCh_p580_2_4, lg00FullCh_p580_2_5,
        lg00FullCh_p580_2_6, lg00FullCh_p580_2_7, lg00FullCh_p580_2_8, lg00FullCh_p580_2_9]) :=
  realPart_of_chunks lg00FullHd_p580_2 (ChunksOk.cons lg00FullCk_p580_2_0 (ChunksOk.cons
    lg00FullCk_p580_2_1 (ChunksOk.cons lg00FullCk_p580_2_2 (ChunksOk.cons lg00FullCk_p580_2_3
    (ChunksOk.cons lg00FullCk_p580_2_4 (ChunksOk.cons lg00FullCk_p580_2_5 (ChunksOk.cons
    lg00FullCk_p580_2_6 (ChunksOk.cons lg00FullCk_p580_2_7 (ChunksOk.cons lg00FullCk_p580_2_8
    (ChunksOk.cons lg00FullCk_p580_2_9 ChunksOk.nil))))))))))

theorem lg00FullCv_p580_3 :
    coverOk lg00Cert.cfgFull [0, 6229] 3 [[0]] = true := by
  decide +kernel

end KAM.LG00Cert
