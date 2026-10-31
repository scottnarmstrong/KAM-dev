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
public import KAM.LG00Cert.Full.D27
public import KAM.LG00Cert.Full.D28
public import KAM.LG00Cert.Full.T1077
public import KAM.LG00Cert.Full.T1078
public import KAM.LG00Cert.Full.T1079
public import KAM.LG00Cert.Full.T1083
public import KAM.LG00Cert.Full.T1084
public import KAM.LG00Cert.Kernel.PlanSplit
public import KAM.LG00Cert.Kernel.SegFast
public import KAM.LG00Cert.Kernel.WitMemo
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Full stage, module 1085 (generated)

Pieces: Sv660 (decide), S660 (segment).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00FullSv_660 :
    partsSegOk lg00CkptFull lg00Jet.prog.ops lg00Cert.weight lg00Cert.cfgFull 660 2807 6295
      ![(chunksPart lg00Cert.weight 128 138 [lg00FullCh_p660_0_0, lg00FullCh_p660_0_1,
      lg00FullCh_p660_0_2, lg00FullCh_p660_0_3, lg00FullCh_p660_0_4, lg00FullCh_p660_0_5,
      lg00FullCh_p660_0_6, lg00FullCh_p660_0_7, lg00FullCh_p660_0_8, lg00FullCh_p660_0_9,
      lg00FullCh_p660_0_10, lg00FullCh_p660_0_11, lg00FullCh_p660_0_12]), ([], 0), ([], 0), ([],
      0)] = true := by
  decide +kernel

theorem lg00SegFull_660 :
    lg00CkptFull.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight
      lg00Cert.cfgFull lg00Cert.piEnc 660 = true :=
  segOk_of_partsSegOk (C := lg00CkptFull) (n := 2) (ops := lg00Jet.prog.ops)
    (K := lg00Cert.emb) (wit := lg00Cert.wit) (W := lg00Cert.weight)
    (cfg := lg00Cert.cfgFull) (pe := lg00Cert.piEnc) (j := 660)
    (a := 2807) (b := 6295) (len := 7236)
    (G := ![[[0], [1], [2]], [[0]], [[0]], [[0]]])
    (R := ![(chunksPart lg00Cert.weight 128 138 [lg00FullCh_p660_0_0, lg00FullCh_p660_0_1,
      lg00FullCh_p660_0_2, lg00FullCh_p660_0_3, lg00FullCh_p660_0_4, lg00FullCh_p660_0_5,
      lg00FullCh_p660_0_6, lg00FullCh_p660_0_7, lg00FullCh_p660_0_8, lg00FullCh_p660_0_9,
      lg00FullCh_p660_0_10, lg00FullCh_p660_0_11, lg00FullCh_p660_0_12]), ([], 0), ([], 0), ([],
      0)])
    (by decide +kernel)
    (forall_fin4 lg00FullCv_p660_0 lg00FullCv_p660_1 lg00FullCv_p660_2 lg00FullCv_p660_3)
    (forall_fin4 (AllP.mem (AllP.cons lg00FullPg_p660_0_0 (AllP.cons lg00FullPg_p660_0_1 (AllP.cons
      lg00FullPg_p660_0_2 AllP.nil)))) (AllP.mem (AllP.cons lg00FullPg_p660_1_0 AllP.nil))
      (AllP.mem (AllP.cons lg00FullPg_p660_2_0 AllP.nil)) (AllP.mem (AllP.cons lg00FullPg_p660_3_0
      AllP.nil)))
    (forall_fin4 lg00FullPrt_p660_0 lg00FullPrt_p660_1 lg00FullPrt_p660_2 lg00FullPrt_p660_3)
    lg00FullSv_660

end KAM.LG00Cert
