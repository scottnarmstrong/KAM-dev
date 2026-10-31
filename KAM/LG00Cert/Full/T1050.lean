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
public import KAM.LG00Cert.Full.D25
public import KAM.LG00Cert.Full.T1044
public import KAM.LG00Cert.Full.T1045
public import KAM.LG00Cert.Full.T1046
public import KAM.LG00Cert.Full.T1049
public import KAM.LG00Cert.Kernel.PlanSplit
public import KAM.LG00Cert.Kernel.SegFast
public import KAM.LG00Cert.Kernel.WitMemo
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Full stage, module 1050 (generated)

Pieces: Sv654 (decide), S654 (segment), Cvp655_0 (decide), Gp655_0_0 (group).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00FullSv_654 :
    partsSegOk lg00CkptFull lg00Jet.prog.ops lg00Cert.weight lg00Cert.cfgFull 654 2807 7198 ![([],
      0), ([], 0), (chunksPart lg00Cert.weight 128 136 [lg00FullCh_p654_2_0, lg00FullCh_p654_2_1,
      lg00FullCh_p654_2_2, lg00FullCh_p654_2_3, lg00FullCh_p654_2_4, lg00FullCh_p654_2_5,
      lg00FullCh_p654_2_6, lg00FullCh_p654_2_7, lg00FullCh_p654_2_8, lg00FullCh_p654_2_9,
      lg00FullCh_p654_2_10, lg00FullCh_p654_2_11, lg00FullCh_p654_2_12]), ([], 0)] = true := by
  decide +kernel

theorem lg00SegFull_654 :
    lg00CkptFull.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight
      lg00Cert.cfgFull lg00Cert.piEnc 654 = true :=
  segOk_of_partsSegOk (C := lg00CkptFull) (n := 2) (ops := lg00Jet.prog.ops)
    (K := lg00Cert.emb) (wit := lg00Cert.wit) (W := lg00Cert.weight)
    (cfg := lg00Cert.cfgFull) (pe := lg00Cert.piEnc) (j := 654)
    (a := 2807) (b := 7198) (len := 7230)
    (G := ![[[0]], [[0]], [[0], [1], [2]], [[0]]])
    (R := ![([], 0), ([], 0), (chunksPart lg00Cert.weight 128 136 [lg00FullCh_p654_2_0,
      lg00FullCh_p654_2_1, lg00FullCh_p654_2_2, lg00FullCh_p654_2_3, lg00FullCh_p654_2_4,
      lg00FullCh_p654_2_5, lg00FullCh_p654_2_6, lg00FullCh_p654_2_7, lg00FullCh_p654_2_8,
      lg00FullCh_p654_2_9, lg00FullCh_p654_2_10, lg00FullCh_p654_2_11, lg00FullCh_p654_2_12]), ([],
      0)])
    (by decide +kernel)
    (forall_fin4 lg00FullCv_p654_0 lg00FullCv_p654_1 lg00FullCv_p654_2 lg00FullCv_p654_3)
    (forall_fin4 (AllP.mem (AllP.cons lg00FullPg_p654_0_0 AllP.nil)) (AllP.mem (AllP.cons
      lg00FullPg_p654_1_0 AllP.nil)) (AllP.mem (AllP.cons lg00FullPg_p654_2_0 (AllP.cons
      lg00FullPg_p654_2_1 (AllP.cons lg00FullPg_p654_2_2 AllP.nil)))) (AllP.mem (AllP.cons
      lg00FullPg_p654_3_0 AllP.nil)))
    (forall_fin4 lg00FullPrt_p654_0 lg00FullPrt_p654_1 lg00FullPrt_p654_2 lg00FullPrt_p654_3)
    lg00FullSv_654

theorem lg00FullCv_p655_0 :
    coverOk lg00Cert.cfgFull [0, 7231] 0 [[0]] = true := by
  decide +kernel

theorem lg00FullPg_p655_0_0 :
    groupOk lg00Cert.cfgFull [0, 7231]
      ((lg00CkptFull.slotPair lg00Cert.weight 2807).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 7199).1.poly)
      0 [0] = true := by
  decide +kernel

end KAM.LG00Cert
