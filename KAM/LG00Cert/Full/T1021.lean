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
public import KAM.LG00Cert.Full.D24
public import KAM.LG00Cert.Full.T1015
public import KAM.LG00Cert.Full.T1016
public import KAM.LG00Cert.Full.T1017
public import KAM.LG00Cert.Full.T1019
public import KAM.LG00Cert.Full.T1020
public import KAM.LG00Cert.Kernel.PlanSplit
public import KAM.LG00Cert.Kernel.SegFast
public import KAM.LG00Cert.Kernel.WitMemo
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Full stage, module 1021 (generated)

Pieces: Sv646 (decide), S646 (segment), Cvp647_0 (decide), Gp647_0_0 (group).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00FullSv_646 :
    partsSegOk lg00CkptFull lg00Jet.prog.ops lg00Cert.weight lg00Cert.cfgFull 646 6350 7143
      ![(chunksPart lg00Cert.weight 128 114 [lg00FullCh_p646_0_0, lg00FullCh_p646_0_1,
      lg00FullCh_p646_0_2, lg00FullCh_p646_0_3, lg00FullCh_p646_0_4, lg00FullCh_p646_0_5,
      lg00FullCh_p646_0_6, lg00FullCh_p646_0_7, lg00FullCh_p646_0_8]), ([], 0), ([], 0), ([], 0)] =
      true := by
  decide +kernel

theorem lg00SegFull_646 :
    lg00CkptFull.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight
      lg00Cert.cfgFull lg00Cert.piEnc 646 = true :=
  segOk_of_partsSegOk (C := lg00CkptFull) (n := 2) (ops := lg00Jet.prog.ops)
    (K := lg00Cert.emb) (wit := lg00Cert.wit) (W := lg00Cert.weight)
    (cfg := lg00Cert.cfgFull) (pe := lg00Cert.piEnc) (j := 646)
    (a := 6350) (b := 7143) (len := 7158)
    (G := ![[[0], [1], [2]], [[0]], [[0]], [[0]]])
    (R := ![(chunksPart lg00Cert.weight 128 114 [lg00FullCh_p646_0_0, lg00FullCh_p646_0_1,
      lg00FullCh_p646_0_2, lg00FullCh_p646_0_3, lg00FullCh_p646_0_4, lg00FullCh_p646_0_5,
      lg00FullCh_p646_0_6, lg00FullCh_p646_0_7, lg00FullCh_p646_0_8]), ([], 0), ([], 0), ([], 0)])
    (by decide +kernel)
    (forall_fin4 lg00FullCv_p646_0 lg00FullCv_p646_1 lg00FullCv_p646_2 lg00FullCv_p646_3)
    (forall_fin4 (AllP.mem (AllP.cons lg00FullPg_p646_0_0 (AllP.cons lg00FullPg_p646_0_1 (AllP.cons
      lg00FullPg_p646_0_2 AllP.nil)))) (AllP.mem (AllP.cons lg00FullPg_p646_1_0 AllP.nil))
      (AllP.mem (AllP.cons lg00FullPg_p646_2_0 AllP.nil)) (AllP.mem (AllP.cons lg00FullPg_p646_3_0
      AllP.nil)))
    (forall_fin4 lg00FullPrt_p646_0 lg00FullPrt_p646_1 lg00FullPrt_p646_2 lg00FullPrt_p646_3)
    lg00FullSv_646

theorem lg00FullCv_p647_0 :
    coverOk lg00Cert.cfgFull [0, 7159] 0 [[0]] = true := by
  decide +kernel

theorem lg00FullPg_p647_0_0 :
    groupOk lg00Cert.cfgFull [0, 7159]
      ((lg00CkptFull.slotPair lg00Cert.weight 6350).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 7144).1.poly)
      0 [0] = true := by
  decide +kernel

end KAM.LG00Cert
