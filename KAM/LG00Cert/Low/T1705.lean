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
public import KAM.LG00Cert.Kernel.PlanSplit
public import KAM.LG00Cert.Kernel.SegFast
public import KAM.LG00Cert.Kernel.WitMemo
public import KAM.LG00Cert.Low.Ckpt
public import KAM.LG00Cert.Low.D24
public import KAM.LG00Cert.Low.T1700
public import KAM.LG00Cert.Low.T1701
public import KAM.LG00Cert.Low.T1702
public import KAM.LG00Cert.Low.T1703
public import KAM.LG00Cert.Low.T1704
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Low stage, module 1705 (generated)

Pieces: Sv1086 (decide), S1086 (segment), Cvp1087_0 (decide).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00LowSv_1086 :
    partsSegOk lg00CkptLow lg00Jet.prog.ops lg00Cert.weight lg00Cert.cfgLow 1086 6353 7144 ![([],
      0), ([], 0), (chunksPart lg00Cert.weight 128 87 [lg00LowCh_p1086_2_0, lg00LowCh_p1086_2_1,
      lg00LowCh_p1086_2_2, lg00LowCh_p1086_2_3, lg00LowCh_p1086_2_4, lg00LowCh_p1086_2_5]), ([],
      0)] = true := by
  decide +kernel

theorem lg00SegLow_1086 :
    lg00CkptLow.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00Cert.cfgLow
      lg00Cert.piEnc 1086 = true :=
  segOk_of_partsSegOk (C := lg00CkptLow) (n := 2) (ops := lg00Jet.prog.ops)
    (K := lg00Cert.emb) (wit := lg00Cert.wit) (W := lg00Cert.weight)
    (cfg := lg00Cert.cfgLow) (pe := lg00Cert.piEnc) (j := 1086)
    (a := 6353) (b := 7144) (len := 7164)
    (G := ![[[0]], [[0]], [[0], [1], [2]], [[0]]])
    (R := ![([], 0), ([], 0), (chunksPart lg00Cert.weight 128 87 [lg00LowCh_p1086_2_0,
      lg00LowCh_p1086_2_1, lg00LowCh_p1086_2_2, lg00LowCh_p1086_2_3, lg00LowCh_p1086_2_4,
      lg00LowCh_p1086_2_5]), ([], 0)])
    (by decide +kernel)
    (forall_fin4 lg00LowCv_p1086_0 lg00LowCv_p1086_1 lg00LowCv_p1086_2 lg00LowCv_p1086_3)
    (forall_fin4 (AllP.mem (AllP.cons lg00LowPg_p1086_0_0 AllP.nil)) (AllP.mem (AllP.cons
      lg00LowPg_p1086_1_0 AllP.nil)) (AllP.mem (AllP.cons lg00LowPg_p1086_2_0 (AllP.cons
      lg00LowPg_p1086_2_1 (AllP.cons lg00LowPg_p1086_2_2 AllP.nil)))) (AllP.mem (AllP.cons
      lg00LowPg_p1086_3_0 AllP.nil)))
    (forall_fin4 lg00LowPrt_p1086_0 lg00LowPrt_p1086_1 lg00LowPrt_p1086_2 lg00LowPrt_p1086_3)
    lg00LowSv_1086

theorem lg00LowCv_p1087_0 :
    coverOk lg00Cert.cfgLow [0, 7165] 0 [[0], [1]] = true := by
  decide +kernel

end KAM.LG00Cert
