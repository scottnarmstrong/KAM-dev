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
public import KAM.LG00Cert.Full.T200
public import KAM.LG00Cert.Full.T201
public import KAM.LG00Cert.Kernel.PlanSplit
public import KAM.LG00Cert.Kernel.SegFast
public import KAM.LG00Cert.Kernel.WitMemo
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Full stage, module 202 (generated)

Pieces: Cp64_0_7 (chunk), Cp64_0_8 (chunk), Cp64_0_9 (chunk), Hp64_0 (head), Rp64_0 (part), Cvp64_1
  (decide), Gp64_1_0 (group).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00FullCk_p64_0_7 :
    chunkOk lg00Cert.cfgFull lg00Cert.weight [0, 311] 0 121 10500 lg00FullCh_p64_0_7 = true := by
  decide +kernel

theorem lg00FullCk_p64_0_8 :
    chunkOk lg00Cert.cfgFull lg00Cert.weight [0, 311] 0 121 12000 lg00FullCh_p64_0_8 = true := by
  decide +kernel

theorem lg00FullCk_p64_0_9 :
    chunkOk lg00Cert.cfgFull lg00Cert.weight [0, 311] 0 121 13500 lg00FullCh_p64_0_9 = true := by
  decide +kernel

theorem lg00FullHd_p64_0 :
    partHeadOk lg00Cert.cfgFull [0, 311]
      ((lg00CkptFull.slotPair lg00Cert.weight 189).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 305).1.poly)
      0 128 121 0 (chunksLen [lg00FullCh_p64_0_0, lg00FullCh_p64_0_1, lg00FullCh_p64_0_2,
        lg00FullCh_p64_0_3, lg00FullCh_p64_0_4, lg00FullCh_p64_0_5, lg00FullCh_p64_0_6,
        lg00FullCh_p64_0_7, lg00FullCh_p64_0_8, lg00FullCh_p64_0_9]) = true := by
  decide +kernel

theorem lg00FullPrt_p64_0 :
    realPart lg00Cert.weight lg00Cert.cfgFull [0, 311]
      ((lg00CkptFull.slotPair lg00Cert.weight 189).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 305).1.poly)
      0 = some (chunksPart lg00Cert.weight 128 121 [lg00FullCh_p64_0_0, lg00FullCh_p64_0_1,
        lg00FullCh_p64_0_2, lg00FullCh_p64_0_3, lg00FullCh_p64_0_4, lg00FullCh_p64_0_5,
        lg00FullCh_p64_0_6, lg00FullCh_p64_0_7, lg00FullCh_p64_0_8, lg00FullCh_p64_0_9]) :=
  realPart_of_chunks lg00FullHd_p64_0 (ChunksOk.cons lg00FullCk_p64_0_0 (ChunksOk.cons
    lg00FullCk_p64_0_1 (ChunksOk.cons lg00FullCk_p64_0_2 (ChunksOk.cons lg00FullCk_p64_0_3
    (ChunksOk.cons lg00FullCk_p64_0_4 (ChunksOk.cons lg00FullCk_p64_0_5 (ChunksOk.cons
    lg00FullCk_p64_0_6 (ChunksOk.cons lg00FullCk_p64_0_7 (ChunksOk.cons lg00FullCk_p64_0_8
    (ChunksOk.cons lg00FullCk_p64_0_9 ChunksOk.nil))))))))))

theorem lg00FullCv_p64_1 :
    coverOk lg00Cert.cfgFull [0, 311] 1 [[0]] = true := by
  decide +kernel

theorem lg00FullPg_p64_1_0 :
    groupOk lg00Cert.cfgFull [0, 311]
      ((lg00CkptFull.slotPair lg00Cert.weight 189).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 305).1.poly)
      1 [0] = true := by
  decide +kernel

end KAM.LG00Cert
