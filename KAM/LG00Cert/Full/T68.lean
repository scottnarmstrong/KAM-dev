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
public import KAM.LG00Cert.Full.D2
public import KAM.LG00Cert.Full.T66
public import KAM.LG00Cert.Full.T67
public import KAM.LG00Cert.Kernel.PlanSplit
public import KAM.LG00Cert.Kernel.SegFast
public import KAM.LG00Cert.Kernel.WitMemo
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Full stage, module 68 (generated)

Pieces: Cp37_0_6 (chunk), Cp37_0_7 (chunk), Hp37_0 (head), Rp37_0 (part), Cvp37_1 (decide),
  Gp37_1_0 (group), Rp37_1 (part), Cvp37_2 (decide), Gp37_2_0 (group).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00FullCk_p37_0_6 :
    chunkOk lg00Cert.cfgFull lg00Cert.weight [0, 186] 0 103 9000 lg00FullCh_p37_0_6 = true := by
  decide +kernel

theorem lg00FullCk_p37_0_7 :
    chunkOk lg00Cert.cfgFull lg00Cert.weight [0, 186] 0 103 10500 lg00FullCh_p37_0_7 = true := by
  decide +kernel

theorem lg00FullHd_p37_0 :
    partHeadOk lg00Cert.cfgFull [0, 186]
      ((lg00CkptFull.slotPair lg00Cert.weight 179).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 175).1.poly)
      0 128 103 0 (chunksLen [lg00FullCh_p37_0_0, lg00FullCh_p37_0_1, lg00FullCh_p37_0_2,
        lg00FullCh_p37_0_3, lg00FullCh_p37_0_4, lg00FullCh_p37_0_5, lg00FullCh_p37_0_6,
        lg00FullCh_p37_0_7]) = true := by
  decide +kernel

theorem lg00FullPrt_p37_0 :
    realPart lg00Cert.weight lg00Cert.cfgFull [0, 186]
      ((lg00CkptFull.slotPair lg00Cert.weight 179).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 175).1.poly)
      0 = some (chunksPart lg00Cert.weight 128 103 [lg00FullCh_p37_0_0, lg00FullCh_p37_0_1,
        lg00FullCh_p37_0_2, lg00FullCh_p37_0_3, lg00FullCh_p37_0_4, lg00FullCh_p37_0_5,
        lg00FullCh_p37_0_6, lg00FullCh_p37_0_7]) :=
  realPart_of_chunks lg00FullHd_p37_0 (ChunksOk.cons lg00FullCk_p37_0_0 (ChunksOk.cons
    lg00FullCk_p37_0_1 (ChunksOk.cons lg00FullCk_p37_0_2 (ChunksOk.cons lg00FullCk_p37_0_3
    (ChunksOk.cons lg00FullCk_p37_0_4 (ChunksOk.cons lg00FullCk_p37_0_5 (ChunksOk.cons
    lg00FullCk_p37_0_6 (ChunksOk.cons lg00FullCk_p37_0_7 ChunksOk.nil))))))))

theorem lg00FullCv_p37_1 :
    coverOk lg00Cert.cfgFull [0, 186] 1 [[0]] = true := by
  decide +kernel

theorem lg00FullPg_p37_1_0 :
    groupOk lg00Cert.cfgFull [0, 186]
      ((lg00CkptFull.slotPair lg00Cert.weight 179).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 175).1.poly)
      1 [0] = true := by
  decide +kernel

theorem lg00FullPrt_p37_1 :
    realPart lg00Cert.weight lg00Cert.cfgFull [0, 186]
      ((lg00CkptFull.slotPair lg00Cert.weight 179).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 175).1.poly)
      1 = some ([], 0) := by
  decide +kernel

theorem lg00FullCv_p37_2 :
    coverOk lg00Cert.cfgFull [0, 186] 2 [[0]] = true := by
  decide +kernel

theorem lg00FullPg_p37_2_0 :
    groupOk lg00Cert.cfgFull [0, 186]
      ((lg00CkptFull.slotPair lg00Cert.weight 179).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 175).1.poly)
      2 [0] = true := by
  decide +kernel

end KAM.LG00Cert
