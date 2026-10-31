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
public import KAM.LG00Cert.Full.T111
public import KAM.LG00Cert.Kernel.PlanSplit
public import KAM.LG00Cert.Kernel.SegFast
public import KAM.LG00Cert.Kernel.WitMemo
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Full stage, module 112 (generated)

Pieces: Cp116_0_4 (chunk), Cp116_0_5 (chunk), Cp116_0_6 (chunk), Cp116_0_7 (chunk), Hp116_0 (head),
  Rp116_0 (part), Cvp116_1 (decide), Gp116_1_0 (group), Rp116_1 (part), Cvp116_2 (decide),
  Gp116_2_0 (group), Rp116_2 (part), Cvp116_3 (decide), Gp116_3_0 (group), Rp116_3 (part), Sv116
  (decide).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00FullCk_p116_0_4 :
    chunkOk lg00Cert.cfgFull lg00Cert.weight [0, 747] 0 103 6000 lg00FullCh_p116_0_4 = true := by
  decide +kernel

theorem lg00FullCk_p116_0_5 :
    chunkOk lg00Cert.cfgFull lg00Cert.weight [0, 747] 0 103 7500 lg00FullCh_p116_0_5 = true := by
  decide +kernel

theorem lg00FullCk_p116_0_6 :
    chunkOk lg00Cert.cfgFull lg00Cert.weight [0, 747] 0 103 9000 lg00FullCh_p116_0_6 = true := by
  decide +kernel

theorem lg00FullCk_p116_0_7 :
    chunkOk lg00Cert.cfgFull lg00Cert.weight [0, 747] 0 103 10500 lg00FullCh_p116_0_7 = true := by
  decide +kernel

theorem lg00FullHd_p116_0 :
    partHeadOk lg00Cert.cfgFull [0, 747]
      ((lg00CkptFull.slotPair lg00Cert.weight 407).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 728).1.poly)
      0 128 103 0 (chunksLen [lg00FullCh_p116_0_0, lg00FullCh_p116_0_1, lg00FullCh_p116_0_2,
        lg00FullCh_p116_0_3, lg00FullCh_p116_0_4, lg00FullCh_p116_0_5, lg00FullCh_p116_0_6,
        lg00FullCh_p116_0_7]) = true := by
  decide +kernel

theorem lg00FullPrt_p116_0 :
    realPart lg00Cert.weight lg00Cert.cfgFull [0, 747]
      ((lg00CkptFull.slotPair lg00Cert.weight 407).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 728).1.poly)
      0 = some (chunksPart lg00Cert.weight 128 103 [lg00FullCh_p116_0_0, lg00FullCh_p116_0_1,
        lg00FullCh_p116_0_2, lg00FullCh_p116_0_3, lg00FullCh_p116_0_4, lg00FullCh_p116_0_5,
        lg00FullCh_p116_0_6, lg00FullCh_p116_0_7]) :=
  realPart_of_chunks lg00FullHd_p116_0 (ChunksOk.cons lg00FullCk_p116_0_0 (ChunksOk.cons
    lg00FullCk_p116_0_1 (ChunksOk.cons lg00FullCk_p116_0_2 (ChunksOk.cons lg00FullCk_p116_0_3
    (ChunksOk.cons lg00FullCk_p116_0_4 (ChunksOk.cons lg00FullCk_p116_0_5 (ChunksOk.cons
    lg00FullCk_p116_0_6 (ChunksOk.cons lg00FullCk_p116_0_7 ChunksOk.nil))))))))

theorem lg00FullCv_p116_1 :
    coverOk lg00Cert.cfgFull [0, 747] 1 [[0]] = true := by
  decide +kernel

theorem lg00FullPg_p116_1_0 :
    groupOk lg00Cert.cfgFull [0, 747]
      ((lg00CkptFull.slotPair lg00Cert.weight 407).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 728).1.poly)
      1 [0] = true := by
  decide +kernel

theorem lg00FullPrt_p116_1 :
    realPart lg00Cert.weight lg00Cert.cfgFull [0, 747]
      ((lg00CkptFull.slotPair lg00Cert.weight 407).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 728).1.poly)
      1 = some ([], 0) := by
  decide +kernel

theorem lg00FullCv_p116_2 :
    coverOk lg00Cert.cfgFull [0, 747] 2 [[0]] = true := by
  decide +kernel

theorem lg00FullPg_p116_2_0 :
    groupOk lg00Cert.cfgFull [0, 747]
      ((lg00CkptFull.slotPair lg00Cert.weight 407).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 728).1.poly)
      2 [0] = true := by
  decide +kernel

theorem lg00FullPrt_p116_2 :
    realPart lg00Cert.weight lg00Cert.cfgFull [0, 747]
      ((lg00CkptFull.slotPair lg00Cert.weight 407).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 728).1.poly)
      2 = some ([], 0) := by
  decide +kernel

theorem lg00FullCv_p116_3 :
    coverOk lg00Cert.cfgFull [0, 747] 3 [[0]] = true := by
  decide +kernel

theorem lg00FullPg_p116_3_0 :
    groupOk lg00Cert.cfgFull [0, 747]
      ((lg00CkptFull.slotPair lg00Cert.weight 407).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 728).1.poly)
      3 [0] = true := by
  decide +kernel

theorem lg00FullPrt_p116_3 :
    realPart lg00Cert.weight lg00Cert.cfgFull [0, 747]
      ((lg00CkptFull.slotPair lg00Cert.weight 407).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 728).1.poly)
      3 = some ([], 0) := by
  decide +kernel

theorem lg00FullSv_116 :
    partsSegOk lg00CkptFull lg00Jet.prog.ops lg00Cert.weight lg00Cert.cfgFull 116 407 728
      ![(chunksPart lg00Cert.weight 128 103 [lg00FullCh_p116_0_0, lg00FullCh_p116_0_1,
      lg00FullCh_p116_0_2, lg00FullCh_p116_0_3, lg00FullCh_p116_0_4, lg00FullCh_p116_0_5,
      lg00FullCh_p116_0_6, lg00FullCh_p116_0_7]), ([], 0), ([], 0), ([], 0)] = true := by
  decide +kernel

end KAM.LG00Cert
