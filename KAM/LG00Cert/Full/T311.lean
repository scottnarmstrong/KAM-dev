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
public import KAM.LG00Cert.Full.D10
public import KAM.LG00Cert.Full.D9
public import KAM.LG00Cert.Full.T306
public import KAM.LG00Cert.Full.T307
public import KAM.LG00Cert.Full.T308
public import KAM.LG00Cert.Full.T310
public import KAM.LG00Cert.Kernel.PlanSplit
public import KAM.LG00Cert.Kernel.SegFast
public import KAM.LG00Cert.Kernel.WitMemo
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Full stage, module 311 (generated)

Pieces: Sv210 (decide), S210 (segment), Cvp211_0 (decide).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00FullSv_210 :
    partsSegOk lg00CkptFull lg00Jet.prog.ops lg00Cert.weight lg00Cert.cfgFull 210 1650 1726 ![([],
      0), ([], 0), (chunksPart lg00Cert.weight 128 106 [lg00FullCh_p210_2_0, lg00FullCh_p210_2_1,
      lg00FullCh_p210_2_2, lg00FullCh_p210_2_3, lg00FullCh_p210_2_4, lg00FullCh_p210_2_5,
      lg00FullCh_p210_2_6, lg00FullCh_p210_2_7]), ([], 0)] = true := by
  decide +kernel

theorem lg00SegFull_210 :
    lg00CkptFull.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight
      lg00Cert.cfgFull lg00Cert.piEnc 210 = true :=
  segOk_of_partsSegOk (C := lg00CkptFull) (n := 2) (ops := lg00Jet.prog.ops)
    (K := lg00Cert.emb) (wit := lg00Cert.wit) (W := lg00Cert.weight)
    (cfg := lg00Cert.cfgFull) (pe := lg00Cert.piEnc) (j := 210)
    (a := 1650) (b := 1726) (len := 1730)
    (G := ![[[0]], [[0]], [[0], [1], [2]], [[0]]])
    (R := ![([], 0), ([], 0), (chunksPart lg00Cert.weight 128 106 [lg00FullCh_p210_2_0,
      lg00FullCh_p210_2_1, lg00FullCh_p210_2_2, lg00FullCh_p210_2_3, lg00FullCh_p210_2_4,
      lg00FullCh_p210_2_5, lg00FullCh_p210_2_6, lg00FullCh_p210_2_7]), ([], 0)])
    (by decide +kernel)
    (forall_fin4 lg00FullCv_p210_0 lg00FullCv_p210_1 lg00FullCv_p210_2 lg00FullCv_p210_3)
    (forall_fin4 (AllP.mem (AllP.cons lg00FullPg_p210_0_0 AllP.nil)) (AllP.mem (AllP.cons
      lg00FullPg_p210_1_0 AllP.nil)) (AllP.mem (AllP.cons lg00FullPg_p210_2_0 (AllP.cons
      lg00FullPg_p210_2_1 (AllP.cons lg00FullPg_p210_2_2 AllP.nil)))) (AllP.mem (AllP.cons
      lg00FullPg_p210_3_0 AllP.nil)))
    (forall_fin4 lg00FullPrt_p210_0 lg00FullPrt_p210_1 lg00FullPrt_p210_2 lg00FullPrt_p210_3)
    lg00FullSv_210

theorem lg00FullCv_p211_0 :
    coverOk lg00Cert.cfgFull [0, 1731] 0 [[0], [1], [2]] = true := by
  decide +kernel

end KAM.LG00Cert
