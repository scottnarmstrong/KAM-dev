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
public import KAM.LG00Cert.Full.T7
public import KAM.LG00Cert.Full.T8
public import KAM.LG00Cert.Kernel.PlanSplit
public import KAM.LG00Cert.Kernel.SegFast
public import KAM.LG00Cert.Kernel.WitMemo
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Full stage, module 9 (generated)

Pieces: S7 (segment), Cvp8_0 (decide), Gp8_0_0 (group), Rp8_0 (part), Cvp8_1 (decide), Gp8_1_0
  (group), Rp8_1 (part), Cvp8_2 (decide), Gp8_2_0 (group), Cp8_2_0 (chunk), Cp8_2_1 (chunk),
  Cp8_2_2 (chunk), Cp8_2_3 (chunk), Cp8_2_4 (chunk), Cp8_2_5 (chunk).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00SegFull_7 :
    lg00CkptFull.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight
      lg00Cert.cfgFull lg00Cert.piEnc 7 = true :=
  segOk_of_partsSegOk (C := lg00CkptFull) (n := 2) (ops := lg00Jet.prog.ops)
    (K := lg00Cert.emb) (wit := lg00Cert.wit) (W := lg00Cert.weight)
    (cfg := lg00Cert.cfgFull) (pe := lg00Cert.piEnc) (j := 7)
    (a := 9) (b := 44) (len := 45)
    (G := ![[[0, 1, 2]], [[0]], [[0]], [[0]]])
    (R := ![(chunksPart lg00Cert.weight 128 101 [lg00FullCh_p7_0_0, lg00FullCh_p7_0_1,
      lg00FullCh_p7_0_2, lg00FullCh_p7_0_3, lg00FullCh_p7_0_4, lg00FullCh_p7_0_5,
      lg00FullCh_p7_0_6]), ([], 0), ([], 0), ([], 0)])
    (by decide +kernel)
    (forall_fin4 lg00FullCv_p7_0 lg00FullCv_p7_1 lg00FullCv_p7_2 lg00FullCv_p7_3)
    (forall_fin4 (AllP.mem (AllP.cons lg00FullPg_p7_0_0 AllP.nil)) (AllP.mem (AllP.cons
      lg00FullPg_p7_1_0 AllP.nil)) (AllP.mem (AllP.cons lg00FullPg_p7_2_0 AllP.nil)) (AllP.mem
      (AllP.cons lg00FullPg_p7_3_0 AllP.nil)))
    (forall_fin4 lg00FullPrt_p7_0 lg00FullPrt_p7_1 lg00FullPrt_p7_2 lg00FullPrt_p7_3)
    lg00FullSv_7

theorem lg00FullCv_p8_0 :
    coverOk lg00Cert.cfgFull [0, 46] 0 [[0]] = true := by
  decide +kernel

theorem lg00FullPg_p8_0_0 :
    groupOk lg00Cert.cfgFull [0, 46]
      ((lg00CkptFull.slotPair lg00Cert.weight 9).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 41).1.poly)
      0 [0] = true := by
  decide +kernel

theorem lg00FullPrt_p8_0 :
    realPart lg00Cert.weight lg00Cert.cfgFull [0, 46]
      ((lg00CkptFull.slotPair lg00Cert.weight 9).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 41).1.poly)
      0 = some ([], 0) := by
  decide +kernel

theorem lg00FullCv_p8_1 :
    coverOk lg00Cert.cfgFull [0, 46] 1 [[0]] = true := by
  decide +kernel

theorem lg00FullPg_p8_1_0 :
    groupOk lg00Cert.cfgFull [0, 46]
      ((lg00CkptFull.slotPair lg00Cert.weight 9).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 41).1.poly)
      1 [0] = true := by
  decide +kernel

theorem lg00FullPrt_p8_1 :
    realPart lg00Cert.weight lg00Cert.cfgFull [0, 46]
      ((lg00CkptFull.slotPair lg00Cert.weight 9).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 41).1.poly)
      1 = some ([], 0) := by
  decide +kernel

theorem lg00FullCv_p8_2 :
    coverOk lg00Cert.cfgFull [0, 46] 2 [[0, 1, 2]] = true := by
  decide +kernel

theorem lg00FullPg_p8_2_0 :
    groupOk lg00Cert.cfgFull [0, 46]
      ((lg00CkptFull.slotPair lg00Cert.weight 9).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 41).1.poly)
      2 [0, 1, 2] = true := by
  decide +kernel

theorem lg00FullCk_p8_2_0 :
    chunkOk lg00Cert.cfgFull lg00Cert.weight [0, 46] 2 102 0 lg00FullCh_p8_2_0 = true := by
  decide +kernel

theorem lg00FullCk_p8_2_1 :
    chunkOk lg00Cert.cfgFull lg00Cert.weight [0, 46] 2 102 1500 lg00FullCh_p8_2_1 = true := by
  decide +kernel

theorem lg00FullCk_p8_2_2 :
    chunkOk lg00Cert.cfgFull lg00Cert.weight [0, 46] 2 102 3000 lg00FullCh_p8_2_2 = true := by
  decide +kernel

theorem lg00FullCk_p8_2_3 :
    chunkOk lg00Cert.cfgFull lg00Cert.weight [0, 46] 2 102 4500 lg00FullCh_p8_2_3 = true := by
  decide +kernel

theorem lg00FullCk_p8_2_4 :
    chunkOk lg00Cert.cfgFull lg00Cert.weight [0, 46] 2 102 6000 lg00FullCh_p8_2_4 = true := by
  decide +kernel

theorem lg00FullCk_p8_2_5 :
    chunkOk lg00Cert.cfgFull lg00Cert.weight [0, 46] 2 102 7500 lg00FullCh_p8_2_5 = true := by
  decide +kernel

end KAM.LG00Cert
