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
public import KAM.LG00Cert.Full.D0
public import KAM.LG00Cert.Full.T11
public import KAM.LG00Cert.Kernel.PlanSplit
public import KAM.LG00Cert.Kernel.SegFast
public import KAM.LG00Cert.Kernel.WitMemo
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Full stage, module 12 (generated)

Pieces: Cp12_0_1 (chunk), Cp12_0_2 (chunk), Cp12_0_3 (chunk), Cp12_0_4 (chunk), Cp12_0_5 (chunk),
  Hp12_0 (head), Rp12_0 (part), Cvp12_1 (decide), Gp12_1_0 (group), Rp12_1 (part), Cvp12_2
  (decide), Gp12_2_0 (group), Rp12_2 (part), Cvp12_3 (decide), Gp12_3_0 (group), Rp12_3 (part).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00FullCk_p12_0_1 :
    chunkOk lg00Cert.cfgFull lg00Cert.weight [0, 66] 0 90 1500 lg00FullCh_p12_0_1 = true := by
  decide +kernel

theorem lg00FullCk_p12_0_2 :
    chunkOk lg00Cert.cfgFull lg00Cert.weight [0, 66] 0 90 3000 lg00FullCh_p12_0_2 = true := by
  decide +kernel

theorem lg00FullCk_p12_0_3 :
    chunkOk lg00Cert.cfgFull lg00Cert.weight [0, 66] 0 90 4500 lg00FullCh_p12_0_3 = true := by
  decide +kernel

theorem lg00FullCk_p12_0_4 :
    chunkOk lg00Cert.cfgFull lg00Cert.weight [0, 66] 0 90 6000 lg00FullCh_p12_0_4 = true := by
  decide +kernel

theorem lg00FullCk_p12_0_5 :
    chunkOk lg00Cert.cfgFull lg00Cert.weight [0, 66] 0 90 7500 lg00FullCh_p12_0_5 = true := by
  decide +kernel

theorem lg00FullHd_p12_0 :
    partHeadOk lg00Cert.cfgFull [0, 66]
      ((lg00CkptFull.slotPair lg00Cert.weight 64).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 62).1.poly)
      0 128 90 0 (chunksLen [lg00FullCh_p12_0_0, lg00FullCh_p12_0_1, lg00FullCh_p12_0_2,
        lg00FullCh_p12_0_3, lg00FullCh_p12_0_4, lg00FullCh_p12_0_5]) = true := by
  decide +kernel

theorem lg00FullPrt_p12_0 :
    realPart lg00Cert.weight lg00Cert.cfgFull [0, 66]
      ((lg00CkptFull.slotPair lg00Cert.weight 64).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 62).1.poly)
      0 = some (chunksPart lg00Cert.weight 128 90 [lg00FullCh_p12_0_0, lg00FullCh_p12_0_1,
        lg00FullCh_p12_0_2, lg00FullCh_p12_0_3, lg00FullCh_p12_0_4, lg00FullCh_p12_0_5]) :=
  realPart_of_chunks lg00FullHd_p12_0 (ChunksOk.cons lg00FullCk_p12_0_0 (ChunksOk.cons
    lg00FullCk_p12_0_1 (ChunksOk.cons lg00FullCk_p12_0_2 (ChunksOk.cons lg00FullCk_p12_0_3
    (ChunksOk.cons lg00FullCk_p12_0_4 (ChunksOk.cons lg00FullCk_p12_0_5 ChunksOk.nil))))))

theorem lg00FullCv_p12_1 :
    coverOk lg00Cert.cfgFull [0, 66] 1 [[0]] = true := by
  decide +kernel

theorem lg00FullPg_p12_1_0 :
    groupOk lg00Cert.cfgFull [0, 66]
      ((lg00CkptFull.slotPair lg00Cert.weight 64).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 62).1.poly)
      1 [0] = true := by
  decide +kernel

theorem lg00FullPrt_p12_1 :
    realPart lg00Cert.weight lg00Cert.cfgFull [0, 66]
      ((lg00CkptFull.slotPair lg00Cert.weight 64).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 62).1.poly)
      1 = some ([], 0) := by
  decide +kernel

theorem lg00FullCv_p12_2 :
    coverOk lg00Cert.cfgFull [0, 66] 2 [[0]] = true := by
  decide +kernel

theorem lg00FullPg_p12_2_0 :
    groupOk lg00Cert.cfgFull [0, 66]
      ((lg00CkptFull.slotPair lg00Cert.weight 64).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 62).1.poly)
      2 [0] = true := by
  decide +kernel

theorem lg00FullPrt_p12_2 :
    realPart lg00Cert.weight lg00Cert.cfgFull [0, 66]
      ((lg00CkptFull.slotPair lg00Cert.weight 64).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 62).1.poly)
      2 = some ([], 0) := by
  decide +kernel

theorem lg00FullCv_p12_3 :
    coverOk lg00Cert.cfgFull [0, 66] 3 [[0]] = true := by
  decide +kernel

theorem lg00FullPg_p12_3_0 :
    groupOk lg00Cert.cfgFull [0, 66]
      ((lg00CkptFull.slotPair lg00Cert.weight 64).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 62).1.poly)
      3 [0] = true := by
  decide +kernel

theorem lg00FullPrt_p12_3 :
    realPart lg00Cert.weight lg00Cert.cfgFull [0, 66]
      ((lg00CkptFull.slotPair lg00Cert.weight 64).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 62).1.poly)
      3 = some ([], 0) := by
  decide +kernel

end KAM.LG00Cert
