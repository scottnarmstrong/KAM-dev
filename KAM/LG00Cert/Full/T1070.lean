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
public import KAM.LG00Cert.Full.D26
public import KAM.LG00Cert.Full.D27
public import KAM.LG00Cert.Full.T1063
public import KAM.LG00Cert.Full.T1064
public import KAM.LG00Cert.Full.T1065
public import KAM.LG00Cert.Full.T1068
public import KAM.LG00Cert.Full.T1069
public import KAM.LG00Cert.Kernel.PlanSplit
public import KAM.LG00Cert.Kernel.SegFast
public import KAM.LG00Cert.Kernel.WitMemo
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Full stage, module 1070 (generated)

Pieces: Sv657 (decide), S657 (segment).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00FullSv_657 :
    partsSegOk lg00CkptFull lg00Jet.prog.ops lg00Cert.weight lg00Cert.cfgFull 657 2807 7200
      ![(chunksPart lg00Cert.weight 128 136 [lg00FullCh_p657_0_0, lg00FullCh_p657_0_1,
      lg00FullCh_p657_0_2, lg00FullCh_p657_0_3, lg00FullCh_p657_0_4, lg00FullCh_p657_0_5,
      lg00FullCh_p657_0_6, lg00FullCh_p657_0_7, lg00FullCh_p657_0_8, lg00FullCh_p657_0_9,
      lg00FullCh_p657_0_10, lg00FullCh_p657_0_11, lg00FullCh_p657_0_12]), ([], 0), ([], 0), ([],
      0)] = true := by
  decide +kernel

theorem lg00SegFull_657 :
    lg00CkptFull.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight
      lg00Cert.cfgFull lg00Cert.piEnc 657 = true :=
  segOk_of_partsSegOk (C := lg00CkptFull) (n := 2) (ops := lg00Jet.prog.ops)
    (K := lg00Cert.emb) (wit := lg00Cert.wit) (W := lg00Cert.weight)
    (cfg := lg00Cert.cfgFull) (pe := lg00Cert.piEnc) (j := 657)
    (a := 2807) (b := 7200) (len := 7233)
    (G := ![[[0], [1], [2]], [[0]], [[0]], [[0]]])
    (R := ![(chunksPart lg00Cert.weight 128 136 [lg00FullCh_p657_0_0, lg00FullCh_p657_0_1,
      lg00FullCh_p657_0_2, lg00FullCh_p657_0_3, lg00FullCh_p657_0_4, lg00FullCh_p657_0_5,
      lg00FullCh_p657_0_6, lg00FullCh_p657_0_7, lg00FullCh_p657_0_8, lg00FullCh_p657_0_9,
      lg00FullCh_p657_0_10, lg00FullCh_p657_0_11, lg00FullCh_p657_0_12]), ([], 0), ([], 0), ([],
      0)])
    (by decide +kernel)
    (forall_fin4 lg00FullCv_p657_0 lg00FullCv_p657_1 lg00FullCv_p657_2 lg00FullCv_p657_3)
    (forall_fin4 (AllP.mem (AllP.cons lg00FullPg_p657_0_0 (AllP.cons lg00FullPg_p657_0_1 (AllP.cons
      lg00FullPg_p657_0_2 AllP.nil)))) (AllP.mem (AllP.cons lg00FullPg_p657_1_0 AllP.nil))
      (AllP.mem (AllP.cons lg00FullPg_p657_2_0 AllP.nil)) (AllP.mem (AllP.cons lg00FullPg_p657_3_0
      AllP.nil)))
    (forall_fin4 lg00FullPrt_p657_0 lg00FullPrt_p657_1 lg00FullPrt_p657_2 lg00FullPrt_p657_3)
    lg00FullSv_657

end KAM.LG00Cert
