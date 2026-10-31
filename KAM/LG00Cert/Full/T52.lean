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
public import KAM.LG00Cert.Full.D1
public import KAM.LG00Cert.Full.T46
public import KAM.LG00Cert.Full.T47
public import KAM.LG00Cert.Full.T48
public import KAM.LG00Cert.Full.T50
public import KAM.LG00Cert.Full.T51
public import KAM.LG00Cert.Kernel.PlanSplit
public import KAM.LG00Cert.Kernel.SegFast
public import KAM.LG00Cert.Kernel.WitMemo
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Full stage, module 52 (generated)

Pieces: Sv29 (decide), S29 (segment), Cvp30_0 (decide).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00FullSv_29 :
    partsSegOk lg00CkptFull lg00Jet.prog.ops lg00Cert.weight lg00Cert.cfgFull 29 66 142 ![([], 0),
      ([], 0), (chunksPart lg00Cert.weight 128 119 [lg00FullCh_p29_2_0, lg00FullCh_p29_2_1,
      lg00FullCh_p29_2_2, lg00FullCh_p29_2_3, lg00FullCh_p29_2_4, lg00FullCh_p29_2_5,
      lg00FullCh_p29_2_6, lg00FullCh_p29_2_7, lg00FullCh_p29_2_8, lg00FullCh_p29_2_9]), ([], 0)] =
      true := by
  decide +kernel

theorem lg00SegFull_29 :
    lg00CkptFull.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight
      lg00Cert.cfgFull lg00Cert.piEnc 29 = true :=
  segOk_of_partsSegOk (C := lg00CkptFull) (n := 2) (ops := lg00Jet.prog.ops)
    (K := lg00Cert.emb) (wit := lg00Cert.wit) (W := lg00Cert.weight)
    (cfg := lg00Cert.cfgFull) (pe := lg00Cert.piEnc) (j := 29)
    (a := 66) (b := 142) (len := 146)
    (G := ![[[0]], [[0]], [[0], [1], [2]], [[0]]])
    (R := ![([], 0), ([], 0), (chunksPart lg00Cert.weight 128 119 [lg00FullCh_p29_2_0,
      lg00FullCh_p29_2_1, lg00FullCh_p29_2_2, lg00FullCh_p29_2_3, lg00FullCh_p29_2_4,
      lg00FullCh_p29_2_5, lg00FullCh_p29_2_6, lg00FullCh_p29_2_7, lg00FullCh_p29_2_8,
      lg00FullCh_p29_2_9]), ([], 0)])
    (by decide +kernel)
    (forall_fin4 lg00FullCv_p29_0 lg00FullCv_p29_1 lg00FullCv_p29_2 lg00FullCv_p29_3)
    (forall_fin4 (AllP.mem (AllP.cons lg00FullPg_p29_0_0 AllP.nil)) (AllP.mem (AllP.cons
      lg00FullPg_p29_1_0 AllP.nil)) (AllP.mem (AllP.cons lg00FullPg_p29_2_0 (AllP.cons
      lg00FullPg_p29_2_1 (AllP.cons lg00FullPg_p29_2_2 AllP.nil)))) (AllP.mem (AllP.cons
      lg00FullPg_p29_3_0 AllP.nil)))
    (forall_fin4 lg00FullPrt_p29_0 lg00FullPrt_p29_1 lg00FullPrt_p29_2 lg00FullPrt_p29_3)
    lg00FullSv_29

theorem lg00FullCv_p30_0 :
    coverOk lg00Cert.cfgFull [0, 147] 0 [[0], [1], [2]] = true := by
  decide +kernel

end KAM.LG00Cert
