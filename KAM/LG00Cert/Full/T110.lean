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
public import KAM.LG00Cert.Full.D6
public import KAM.LG00Cert.Kernel.PlanSplit
public import KAM.LG00Cert.Kernel.SegFast
public import KAM.LG00Cert.Kernel.WitMemo
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Full stage, module 110 (generated)

Pieces: Gp115_0_0 (group), Cp115_0_0 (chunk), Cp115_0_1 (chunk), Cp115_0_2 (chunk), Cp115_0_3
  (chunk), Cp115_0_4 (chunk), Cp115_0_5 (chunk), Cp115_0_6 (chunk), Cp115_0_7 (chunk), Hp115_0
  (head), Rp115_0 (part), Cvp115_1 (decide), Gp115_1_0 (group), Rp115_1 (part), Cvp115_2 (decide).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00FullPg_p115_0_0 :
    groupOk lg00Cert.cfgFull [0, 746]
      ((lg00CkptFull.slotPair lg00Cert.weight 406).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 728).1.poly)
      0 [0, 1, 2] = true := by
  decide +kernel

theorem lg00FullCk_p115_0_0 :
    chunkOk lg00Cert.cfgFull lg00Cert.weight [0, 746] 0 103 0 lg00FullCh_p115_0_0 = true := by
  decide +kernel

theorem lg00FullCk_p115_0_1 :
    chunkOk lg00Cert.cfgFull lg00Cert.weight [0, 746] 0 103 1500 lg00FullCh_p115_0_1 = true := by
  decide +kernel

theorem lg00FullCk_p115_0_2 :
    chunkOk lg00Cert.cfgFull lg00Cert.weight [0, 746] 0 103 3000 lg00FullCh_p115_0_2 = true := by
  decide +kernel

theorem lg00FullCk_p115_0_3 :
    chunkOk lg00Cert.cfgFull lg00Cert.weight [0, 746] 0 103 4500 lg00FullCh_p115_0_3 = true := by
  decide +kernel

theorem lg00FullCk_p115_0_4 :
    chunkOk lg00Cert.cfgFull lg00Cert.weight [0, 746] 0 103 6000 lg00FullCh_p115_0_4 = true := by
  decide +kernel

theorem lg00FullCk_p115_0_5 :
    chunkOk lg00Cert.cfgFull lg00Cert.weight [0, 746] 0 103 7500 lg00FullCh_p115_0_5 = true := by
  decide +kernel

theorem lg00FullCk_p115_0_6 :
    chunkOk lg00Cert.cfgFull lg00Cert.weight [0, 746] 0 103 9000 lg00FullCh_p115_0_6 = true := by
  decide +kernel

theorem lg00FullCk_p115_0_7 :
    chunkOk lg00Cert.cfgFull lg00Cert.weight [0, 746] 0 103 10500 lg00FullCh_p115_0_7 = true := by
  decide +kernel

theorem lg00FullHd_p115_0 :
    partHeadOk lg00Cert.cfgFull [0, 746]
      ((lg00CkptFull.slotPair lg00Cert.weight 406).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 728).1.poly)
      0 128 103 0 (chunksLen [lg00FullCh_p115_0_0, lg00FullCh_p115_0_1, lg00FullCh_p115_0_2,
        lg00FullCh_p115_0_3, lg00FullCh_p115_0_4, lg00FullCh_p115_0_5, lg00FullCh_p115_0_6,
        lg00FullCh_p115_0_7]) = true := by
  decide +kernel

theorem lg00FullPrt_p115_0 :
    realPart lg00Cert.weight lg00Cert.cfgFull [0, 746]
      ((lg00CkptFull.slotPair lg00Cert.weight 406).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 728).1.poly)
      0 = some (chunksPart lg00Cert.weight 128 103 [lg00FullCh_p115_0_0, lg00FullCh_p115_0_1,
        lg00FullCh_p115_0_2, lg00FullCh_p115_0_3, lg00FullCh_p115_0_4, lg00FullCh_p115_0_5,
        lg00FullCh_p115_0_6, lg00FullCh_p115_0_7]) :=
  realPart_of_chunks lg00FullHd_p115_0 (ChunksOk.cons lg00FullCk_p115_0_0 (ChunksOk.cons
    lg00FullCk_p115_0_1 (ChunksOk.cons lg00FullCk_p115_0_2 (ChunksOk.cons lg00FullCk_p115_0_3
    (ChunksOk.cons lg00FullCk_p115_0_4 (ChunksOk.cons lg00FullCk_p115_0_5 (ChunksOk.cons
    lg00FullCk_p115_0_6 (ChunksOk.cons lg00FullCk_p115_0_7 ChunksOk.nil))))))))

theorem lg00FullCv_p115_1 :
    coverOk lg00Cert.cfgFull [0, 746] 1 [[0]] = true := by
  decide +kernel

theorem lg00FullPg_p115_1_0 :
    groupOk lg00Cert.cfgFull [0, 746]
      ((lg00CkptFull.slotPair lg00Cert.weight 406).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 728).1.poly)
      1 [0] = true := by
  decide +kernel

theorem lg00FullPrt_p115_1 :
    realPart lg00Cert.weight lg00Cert.cfgFull [0, 746]
      ((lg00CkptFull.slotPair lg00Cert.weight 406).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 728).1.poly)
      1 = some ([], 0) := by
  decide +kernel

theorem lg00FullCv_p115_2 :
    coverOk lg00Cert.cfgFull [0, 746] 2 [[0]] = true := by
  decide +kernel

end KAM.LG00Cert
