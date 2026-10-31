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
public import KAM.LG00Cert.Full.D18
public import KAM.LG00Cert.Full.D19
public import KAM.LG00Cert.Full.T721
public import KAM.LG00Cert.Full.T722
public import KAM.LG00Cert.Kernel.PlanSplit
public import KAM.LG00Cert.Kernel.SegFast
public import KAM.LG00Cert.Kernel.WitMemo
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Full stage, module 723 (generated)

Pieces: Cp454_2_6 (chunk), Cp454_2_7 (chunk), Cp454_2_8 (chunk), Cp454_2_9 (chunk), Hp454_2 (head),
  Rp454_2 (part), Cvp454_3 (decide).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00FullCk_p454_2_6 :
    chunkOk lg00Cert.cfgFull lg00Cert.weight [0, 4483] 2 121 9000 lg00FullCh_p454_2_6 = true := by
  decide +kernel

theorem lg00FullCk_p454_2_7 :
    chunkOk lg00Cert.cfgFull lg00Cert.weight [0, 4483] 2 121 10500 lg00FullCh_p454_2_7 = true := by
  decide +kernel

theorem lg00FullCk_p454_2_8 :
    chunkOk lg00Cert.cfgFull lg00Cert.weight [0, 4483] 2 121 12000 lg00FullCh_p454_2_8 = true := by
  decide +kernel

theorem lg00FullCk_p454_2_9 :
    chunkOk lg00Cert.cfgFull lg00Cert.weight [0, 4483] 2 121 13500 lg00FullCh_p454_2_9 = true := by
  decide +kernel

theorem lg00FullHd_p454_2 :
    partHeadOk lg00Cert.cfgFull [0, 4483]
      ((lg00CkptFull.slotPair lg00Cert.weight 3674).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 4468).1.poly)
      2 128 121 0 (chunksLen [lg00FullCh_p454_2_0, lg00FullCh_p454_2_1, lg00FullCh_p454_2_2,
        lg00FullCh_p454_2_3, lg00FullCh_p454_2_4, lg00FullCh_p454_2_5, lg00FullCh_p454_2_6,
        lg00FullCh_p454_2_7, lg00FullCh_p454_2_8, lg00FullCh_p454_2_9]) = true := by
  decide +kernel

theorem lg00FullPrt_p454_2 :
    realPart lg00Cert.weight lg00Cert.cfgFull [0, 4483]
      ((lg00CkptFull.slotPair lg00Cert.weight 3674).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 4468).1.poly)
      2 = some (chunksPart lg00Cert.weight 128 121 [lg00FullCh_p454_2_0, lg00FullCh_p454_2_1,
        lg00FullCh_p454_2_2, lg00FullCh_p454_2_3, lg00FullCh_p454_2_4, lg00FullCh_p454_2_5,
        lg00FullCh_p454_2_6, lg00FullCh_p454_2_7, lg00FullCh_p454_2_8, lg00FullCh_p454_2_9]) :=
  realPart_of_chunks lg00FullHd_p454_2 (ChunksOk.cons lg00FullCk_p454_2_0 (ChunksOk.cons
    lg00FullCk_p454_2_1 (ChunksOk.cons lg00FullCk_p454_2_2 (ChunksOk.cons lg00FullCk_p454_2_3
    (ChunksOk.cons lg00FullCk_p454_2_4 (ChunksOk.cons lg00FullCk_p454_2_5 (ChunksOk.cons
    lg00FullCk_p454_2_6 (ChunksOk.cons lg00FullCk_p454_2_7 (ChunksOk.cons lg00FullCk_p454_2_8
    (ChunksOk.cons lg00FullCk_p454_2_9 ChunksOk.nil))))))))))

theorem lg00FullCv_p454_3 :
    coverOk lg00Cert.cfgFull [0, 4483] 3 [[0]] = true := by
  decide +kernel

end KAM.LG00Cert
