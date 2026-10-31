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
public import KAM.LG00Cert.Full.T104
public import KAM.LG00Cert.Full.T105
public import KAM.LG00Cert.Kernel.PlanSplit
public import KAM.LG00Cert.Kernel.SegFast
public import KAM.LG00Cert.Kernel.WitMemo
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Full stage, module 106 (generated)

Pieces: Gp112_1_0 (group), Rp112_1 (part), Cvp112_2 (decide), Gp112_2_0 (group), Rp112_2 (part),
  Cvp112_3 (decide), Gp112_3_0 (group), Rp112_3 (part), Sv112 (decide), S112 (segment), Cvp113_0
  (decide), Gp113_0_0 (group), Rp113_0 (part), Cvp113_1 (decide), Gp113_1_0 (group), Rp113_1
  (part).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00FullPg_p112_1_0 :
    groupOk lg00Cert.cfgFull [0, 743]
      ((lg00CkptFull.slotPair lg00Cert.weight 405).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 728).1.poly)
      1 [0] = true := by
  decide +kernel

theorem lg00FullPrt_p112_1 :
    realPart lg00Cert.weight lg00Cert.cfgFull [0, 743]
      ((lg00CkptFull.slotPair lg00Cert.weight 405).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 728).1.poly)
      1 = some ([], 0) := by
  decide +kernel

theorem lg00FullCv_p112_2 :
    coverOk lg00Cert.cfgFull [0, 743] 2 [[0]] = true := by
  decide +kernel

theorem lg00FullPg_p112_2_0 :
    groupOk lg00Cert.cfgFull [0, 743]
      ((lg00CkptFull.slotPair lg00Cert.weight 405).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 728).1.poly)
      2 [0] = true := by
  decide +kernel

theorem lg00FullPrt_p112_2 :
    realPart lg00Cert.weight lg00Cert.cfgFull [0, 743]
      ((lg00CkptFull.slotPair lg00Cert.weight 405).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 728).1.poly)
      2 = some ([], 0) := by
  decide +kernel

theorem lg00FullCv_p112_3 :
    coverOk lg00Cert.cfgFull [0, 743] 3 [[0]] = true := by
  decide +kernel

theorem lg00FullPg_p112_3_0 :
    groupOk lg00Cert.cfgFull [0, 743]
      ((lg00CkptFull.slotPair lg00Cert.weight 405).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 728).1.poly)
      3 [0] = true := by
  decide +kernel

theorem lg00FullPrt_p112_3 :
    realPart lg00Cert.weight lg00Cert.cfgFull [0, 743]
      ((lg00CkptFull.slotPair lg00Cert.weight 405).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 728).1.poly)
      3 = some ([], 0) := by
  decide +kernel

theorem lg00FullSv_112 :
    partsSegOk lg00CkptFull lg00Jet.prog.ops lg00Cert.weight lg00Cert.cfgFull 112 405 728
      ![(chunksPart lg00Cert.weight 128 114 [lg00FullCh_p112_0_0, lg00FullCh_p112_0_1,
      lg00FullCh_p112_0_2, lg00FullCh_p112_0_3, lg00FullCh_p112_0_4, lg00FullCh_p112_0_5,
      lg00FullCh_p112_0_6, lg00FullCh_p112_0_7, lg00FullCh_p112_0_8]), ([], 0), ([], 0), ([], 0)] =
      true := by
  decide +kernel

theorem lg00SegFull_112 :
    lg00CkptFull.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight
      lg00Cert.cfgFull lg00Cert.piEnc 112 = true :=
  segOk_of_partsSegOk (C := lg00CkptFull) (n := 2) (ops := lg00Jet.prog.ops)
    (K := lg00Cert.emb) (wit := lg00Cert.wit) (W := lg00Cert.weight)
    (cfg := lg00Cert.cfgFull) (pe := lg00Cert.piEnc) (j := 112)
    (a := 405) (b := 728) (len := 743)
    (G := ![[[0, 1, 2]], [[0]], [[0]], [[0]]])
    (R := ![(chunksPart lg00Cert.weight 128 114 [lg00FullCh_p112_0_0, lg00FullCh_p112_0_1,
      lg00FullCh_p112_0_2, lg00FullCh_p112_0_3, lg00FullCh_p112_0_4, lg00FullCh_p112_0_5,
      lg00FullCh_p112_0_6, lg00FullCh_p112_0_7, lg00FullCh_p112_0_8]), ([], 0), ([], 0), ([], 0)])
    (by decide +kernel)
    (forall_fin4 lg00FullCv_p112_0 lg00FullCv_p112_1 lg00FullCv_p112_2 lg00FullCv_p112_3)
    (forall_fin4 (AllP.mem (AllP.cons lg00FullPg_p112_0_0 AllP.nil)) (AllP.mem (AllP.cons
      lg00FullPg_p112_1_0 AllP.nil)) (AllP.mem (AllP.cons lg00FullPg_p112_2_0 AllP.nil)) (AllP.mem
      (AllP.cons lg00FullPg_p112_3_0 AllP.nil)))
    (forall_fin4 lg00FullPrt_p112_0 lg00FullPrt_p112_1 lg00FullPrt_p112_2 lg00FullPrt_p112_3)
    lg00FullSv_112

theorem lg00FullCv_p113_0 :
    coverOk lg00Cert.cfgFull [0, 744] 0 [[0]] = true := by
  decide +kernel

theorem lg00FullPg_p113_0_0 :
    groupOk lg00Cert.cfgFull [0, 744]
      ((lg00CkptFull.slotPair lg00Cert.weight 405).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 729).1.poly)
      0 [0] = true := by
  decide +kernel

theorem lg00FullPrt_p113_0 :
    realPart lg00Cert.weight lg00Cert.cfgFull [0, 744]
      ((lg00CkptFull.slotPair lg00Cert.weight 405).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 729).1.poly)
      0 = some ([], 0) := by
  decide +kernel

theorem lg00FullCv_p113_1 :
    coverOk lg00Cert.cfgFull [0, 744] 1 [[0]] = true := by
  decide +kernel

theorem lg00FullPg_p113_1_0 :
    groupOk lg00Cert.cfgFull [0, 744]
      ((lg00CkptFull.slotPair lg00Cert.weight 405).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 729).1.poly)
      1 [0] = true := by
  decide +kernel

theorem lg00FullPrt_p113_1 :
    realPart lg00Cert.weight lg00Cert.cfgFull [0, 744]
      ((lg00CkptFull.slotPair lg00Cert.weight 405).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 729).1.poly)
      1 = some ([], 0) := by
  decide +kernel

end KAM.LG00Cert
