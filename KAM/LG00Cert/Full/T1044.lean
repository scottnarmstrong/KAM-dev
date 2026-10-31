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
public import KAM.LG00Cert.Full.T1037
public import KAM.LG00Cert.Full.T1038
public import KAM.LG00Cert.Full.T1039
public import KAM.LG00Cert.Full.T1042
public import KAM.LG00Cert.Full.T1043
public import KAM.LG00Cert.Kernel.PlanSplit
public import KAM.LG00Cert.Kernel.SegFast
public import KAM.LG00Cert.Kernel.WitMemo
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Full stage, module 1044 (generated)

Pieces: Sv653 (decide), S653 (segment), Cvp654_0 (decide), Gp654_0_0 (group).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00FullSv_653 :
    partsSegOk lg00CkptFull lg00Jet.prog.ops lg00Cert.weight lg00Cert.cfgFull 653 2807 7197
      ![(chunksPart lg00Cert.weight 128 136 [lg00FullCh_p653_0_0, lg00FullCh_p653_0_1,
      lg00FullCh_p653_0_2, lg00FullCh_p653_0_3, lg00FullCh_p653_0_4, lg00FullCh_p653_0_5,
      lg00FullCh_p653_0_6, lg00FullCh_p653_0_7, lg00FullCh_p653_0_8, lg00FullCh_p653_0_9,
      lg00FullCh_p653_0_10, lg00FullCh_p653_0_11, lg00FullCh_p653_0_12]), ([], 0), ([], 0), ([],
      0)] = true := by
  decide +kernel

theorem lg00SegFull_653 :
    lg00CkptFull.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight
      lg00Cert.cfgFull lg00Cert.piEnc 653 = true :=
  segOk_of_partsSegOk (C := lg00CkptFull) (n := 2) (ops := lg00Jet.prog.ops)
    (K := lg00Cert.emb) (wit := lg00Cert.wit) (W := lg00Cert.weight)
    (cfg := lg00Cert.cfgFull) (pe := lg00Cert.piEnc) (j := 653)
    (a := 2807) (b := 7197) (len := 7229)
    (G := ![[[0], [1], [2]], [[0]], [[0]], [[0]]])
    (R := ![(chunksPart lg00Cert.weight 128 136 [lg00FullCh_p653_0_0, lg00FullCh_p653_0_1,
      lg00FullCh_p653_0_2, lg00FullCh_p653_0_3, lg00FullCh_p653_0_4, lg00FullCh_p653_0_5,
      lg00FullCh_p653_0_6, lg00FullCh_p653_0_7, lg00FullCh_p653_0_8, lg00FullCh_p653_0_9,
      lg00FullCh_p653_0_10, lg00FullCh_p653_0_11, lg00FullCh_p653_0_12]), ([], 0), ([], 0), ([],
      0)])
    (by decide +kernel)
    (forall_fin4 lg00FullCv_p653_0 lg00FullCv_p653_1 lg00FullCv_p653_2 lg00FullCv_p653_3)
    (forall_fin4 (AllP.mem (AllP.cons lg00FullPg_p653_0_0 (AllP.cons lg00FullPg_p653_0_1 (AllP.cons
      lg00FullPg_p653_0_2 AllP.nil)))) (AllP.mem (AllP.cons lg00FullPg_p653_1_0 AllP.nil))
      (AllP.mem (AllP.cons lg00FullPg_p653_2_0 AllP.nil)) (AllP.mem (AllP.cons lg00FullPg_p653_3_0
      AllP.nil)))
    (forall_fin4 lg00FullPrt_p653_0 lg00FullPrt_p653_1 lg00FullPrt_p653_2 lg00FullPrt_p653_3)
    lg00FullSv_653

theorem lg00FullCv_p654_0 :
    coverOk lg00Cert.cfgFull [0, 7230] 0 [[0]] = true := by
  decide +kernel

theorem lg00FullPg_p654_0_0 :
    groupOk lg00Cert.cfgFull [0, 7230]
      ((lg00CkptFull.slotPair lg00Cert.weight 2807).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 7198).1.poly)
      0 [0] = true := by
  decide +kernel

end KAM.LG00Cert
