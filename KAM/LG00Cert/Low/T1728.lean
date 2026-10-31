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
public import KAM.LG00Cert.Low.D25
public import KAM.LG00Cert.Low.T1723
public import KAM.LG00Cert.Low.T1724
public import KAM.LG00Cert.Low.T1725
public import KAM.LG00Cert.Low.T1726
public import KAM.LG00Cert.Low.T1727
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Low stage, module 1728 (generated)

Pieces: Sv1091 (decide), S1091 (segment).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00LowSv_1091 :
    partsSegOk lg00CkptLow lg00Jet.prog.ops lg00Cert.weight lg00Cert.cfgLow 1091 6353 7145 ![([],
      0), ([], 0), (chunksPart lg00Cert.weight 128 87 [lg00LowCh_p1091_2_0, lg00LowCh_p1091_2_1,
      lg00LowCh_p1091_2_2, lg00LowCh_p1091_2_3, lg00LowCh_p1091_2_4, lg00LowCh_p1091_2_5]), ([],
      0)] = true := by
  decide +kernel

theorem lg00SegLow_1091 :
    lg00CkptLow.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00Cert.cfgLow
      lg00Cert.piEnc 1091 = true :=
  segOk_of_partsSegOk (C := lg00CkptLow) (n := 2) (ops := lg00Jet.prog.ops)
    (K := lg00Cert.emb) (wit := lg00Cert.wit) (W := lg00Cert.weight)
    (cfg := lg00Cert.cfgLow) (pe := lg00Cert.piEnc) (j := 1091)
    (a := 6353) (b := 7145) (len := 7169)
    (G := ![[[0]], [[0]], [[0], [1], [2]], [[0]]])
    (R := ![([], 0), ([], 0), (chunksPart lg00Cert.weight 128 87 [lg00LowCh_p1091_2_0,
      lg00LowCh_p1091_2_1, lg00LowCh_p1091_2_2, lg00LowCh_p1091_2_3, lg00LowCh_p1091_2_4,
      lg00LowCh_p1091_2_5]), ([], 0)])
    (by decide +kernel)
    (forall_fin4 lg00LowCv_p1091_0 lg00LowCv_p1091_1 lg00LowCv_p1091_2 lg00LowCv_p1091_3)
    (forall_fin4 (AllP.mem (AllP.cons lg00LowPg_p1091_0_0 AllP.nil)) (AllP.mem (AllP.cons
      lg00LowPg_p1091_1_0 AllP.nil)) (AllP.mem (AllP.cons lg00LowPg_p1091_2_0 (AllP.cons
      lg00LowPg_p1091_2_1 (AllP.cons lg00LowPg_p1091_2_2 AllP.nil)))) (AllP.mem (AllP.cons
      lg00LowPg_p1091_3_0 AllP.nil)))
    (forall_fin4 lg00LowPrt_p1091_0 lg00LowPrt_p1091_1 lg00LowPrt_p1091_2 lg00LowPrt_p1091_3)
    lg00LowSv_1091

end KAM.LG00Cert
