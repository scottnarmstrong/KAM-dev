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
public import KAM.LG00Cert.Full.T106
public import KAM.LG00Cert.Full.T107
public import KAM.LG00Cert.Kernel.PlanSplit
public import KAM.LG00Cert.Kernel.SegFast
public import KAM.LG00Cert.Kernel.WitMemo
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Full stage, module 108 (generated)

Pieces: Gp113_3_0 (group), Rp113_3 (part), Sv113 (decide), S113 (segment), Cvp114_0 (decide),
  Gp114_0_0 (group), Rp114_0 (part), Cvp114_1 (decide), Gp114_1_0 (group), Rp114_1 (part), Cvp114_2
  (decide), Gp114_2_0 (group), Cp114_2_0 (chunk), Cp114_2_1 (chunk).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00FullPg_p113_3_0 :
    groupOk lg00Cert.cfgFull [0, 744]
      ((lg00CkptFull.slotPair lg00Cert.weight 405).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 729).1.poly)
      3 [0] = true := by
  decide +kernel

theorem lg00FullPrt_p113_3 :
    realPart lg00Cert.weight lg00Cert.cfgFull [0, 744]
      ((lg00CkptFull.slotPair lg00Cert.weight 405).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 729).1.poly)
      3 = some ([], 0) := by
  decide +kernel

theorem lg00FullSv_113 :
    partsSegOk lg00CkptFull lg00Jet.prog.ops lg00Cert.weight lg00Cert.cfgFull 113 405 729 ![([],
      0), ([], 0), (chunksPart lg00Cert.weight 128 114 [lg00FullCh_p113_2_0, lg00FullCh_p113_2_1,
      lg00FullCh_p113_2_2, lg00FullCh_p113_2_3, lg00FullCh_p113_2_4, lg00FullCh_p113_2_5,
      lg00FullCh_p113_2_6, lg00FullCh_p113_2_7, lg00FullCh_p113_2_8]), ([], 0)] = true := by
  decide +kernel

theorem lg00SegFull_113 :
    lg00CkptFull.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight
      lg00Cert.cfgFull lg00Cert.piEnc 113 = true :=
  segOk_of_partsSegOk (C := lg00CkptFull) (n := 2) (ops := lg00Jet.prog.ops)
    (K := lg00Cert.emb) (wit := lg00Cert.wit) (W := lg00Cert.weight)
    (cfg := lg00Cert.cfgFull) (pe := lg00Cert.piEnc) (j := 113)
    (a := 405) (b := 729) (len := 744)
    (G := ![[[0]], [[0]], [[0, 1, 2]], [[0]]])
    (R := ![([], 0), ([], 0), (chunksPart lg00Cert.weight 128 114 [lg00FullCh_p113_2_0,
      lg00FullCh_p113_2_1, lg00FullCh_p113_2_2, lg00FullCh_p113_2_3, lg00FullCh_p113_2_4,
      lg00FullCh_p113_2_5, lg00FullCh_p113_2_6, lg00FullCh_p113_2_7, lg00FullCh_p113_2_8]), ([],
      0)])
    (by decide +kernel)
    (forall_fin4 lg00FullCv_p113_0 lg00FullCv_p113_1 lg00FullCv_p113_2 lg00FullCv_p113_3)
    (forall_fin4 (AllP.mem (AllP.cons lg00FullPg_p113_0_0 AllP.nil)) (AllP.mem (AllP.cons
      lg00FullPg_p113_1_0 AllP.nil)) (AllP.mem (AllP.cons lg00FullPg_p113_2_0 AllP.nil)) (AllP.mem
      (AllP.cons lg00FullPg_p113_3_0 AllP.nil)))
    (forall_fin4 lg00FullPrt_p113_0 lg00FullPrt_p113_1 lg00FullPrt_p113_2 lg00FullPrt_p113_3)
    lg00FullSv_113

theorem lg00FullCv_p114_0 :
    coverOk lg00Cert.cfgFull [0, 745] 0 [[0]] = true := by
  decide +kernel

theorem lg00FullPg_p114_0_0 :
    groupOk lg00Cert.cfgFull [0, 745]
      ((lg00CkptFull.slotPair lg00Cert.weight 405).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 730).1.poly)
      0 [0] = true := by
  decide +kernel

theorem lg00FullPrt_p114_0 :
    realPart lg00Cert.weight lg00Cert.cfgFull [0, 745]
      ((lg00CkptFull.slotPair lg00Cert.weight 405).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 730).1.poly)
      0 = some ([], 0) := by
  decide +kernel

theorem lg00FullCv_p114_1 :
    coverOk lg00Cert.cfgFull [0, 745] 1 [[0]] = true := by
  decide +kernel

theorem lg00FullPg_p114_1_0 :
    groupOk lg00Cert.cfgFull [0, 745]
      ((lg00CkptFull.slotPair lg00Cert.weight 405).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 730).1.poly)
      1 [0] = true := by
  decide +kernel

theorem lg00FullPrt_p114_1 :
    realPart lg00Cert.weight lg00Cert.cfgFull [0, 745]
      ((lg00CkptFull.slotPair lg00Cert.weight 405).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 730).1.poly)
      1 = some ([], 0) := by
  decide +kernel

theorem lg00FullCv_p114_2 :
    coverOk lg00Cert.cfgFull [0, 745] 2 [[0, 1, 2]] = true := by
  decide +kernel

theorem lg00FullPg_p114_2_0 :
    groupOk lg00Cert.cfgFull [0, 745]
      ((lg00CkptFull.slotPair lg00Cert.weight 405).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 730).1.poly)
      2 [0, 1, 2] = true := by
  decide +kernel

theorem lg00FullCk_p114_2_0 :
    chunkOk lg00Cert.cfgFull lg00Cert.weight [0, 745] 2 114 0 lg00FullCh_p114_2_0 = true := by
  decide +kernel

theorem lg00FullCk_p114_2_1 :
    chunkOk lg00Cert.cfgFull lg00Cert.weight [0, 745] 2 114 1500 lg00FullCh_p114_2_1 = true := by
  decide +kernel

end KAM.LG00Cert
