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
public import KAM.LG00Cert.Low.D27
public import KAM.LG00Cert.Low.D28
public import KAM.LG00Cert.Low.T1845
public import KAM.LG00Cert.Low.T1846
public import KAM.LG00Cert.Low.T1847
public import KAM.LG00Cert.Low.T1848
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Low stage, module 1849 (generated)

Pieces: Sv1135 (decide), S1135 (segment), S1136 (segment), Cvp1137_0 (decide).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00LowSv_1135 :
    partsSegOk lg00CkptLow lg00Jet.prog.ops lg00Cert.weight lg00Cert.cfgLow 1135 2807 6243
      ![(chunksPart lg00Cert.weight 128 78 [lg00LowCh_p1135_0_0, lg00LowCh_p1135_0_1,
      lg00LowCh_p1135_0_2, lg00LowCh_p1135_0_3, lg00LowCh_p1135_0_4]), ([], 0), ([], 0), ([], 0)] =
      true := by
  decide +kernel

theorem lg00SegLow_1135 :
    lg00CkptLow.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00Cert.cfgLow
      lg00Cert.piEnc 1135 = true :=
  segOk_of_partsSegOk (C := lg00CkptLow) (n := 2) (ops := lg00Jet.prog.ops)
    (K := lg00Cert.emb) (wit := lg00Cert.wit) (W := lg00Cert.weight)
    (cfg := lg00Cert.cfgLow) (pe := lg00Cert.piEnc) (j := 1135)
    (a := 2807) (b := 6243) (len := 7271)
    (G := ![[[0], [1]], [[0]], [[0]], [[0]]])
    (R := ![(chunksPart lg00Cert.weight 128 78 [lg00LowCh_p1135_0_0, lg00LowCh_p1135_0_1,
      lg00LowCh_p1135_0_2, lg00LowCh_p1135_0_3, lg00LowCh_p1135_0_4]), ([], 0), ([], 0), ([], 0)])
    (by decide +kernel)
    (forall_fin4 lg00LowCv_p1135_0 lg00LowCv_p1135_1 lg00LowCv_p1135_2 lg00LowCv_p1135_3)
    (forall_fin4 (AllP.mem (AllP.cons lg00LowPg_p1135_0_0 (AllP.cons lg00LowPg_p1135_0_1
      AllP.nil))) (AllP.mem (AllP.cons lg00LowPg_p1135_1_0 AllP.nil)) (AllP.mem (AllP.cons
      lg00LowPg_p1135_2_0 AllP.nil)) (AllP.mem (AllP.cons lg00LowPg_p1135_3_0 AllP.nil)))
    (forall_fin4 lg00LowPrt_p1135_0 lg00LowPrt_p1135_1 lg00LowPrt_p1135_2 lg00LowPrt_p1135_3)
    lg00LowSv_1135

theorem lg00SegLow_1136 :
    lg00CkptLow.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00Cert.cfgLow
      lg00Cert.piEnc 1136 = true := by
  rw [segOk_eq_fast]
  decide +kernel

theorem lg00LowCv_p1137_0 :
    coverOk lg00Cert.cfgLow [0, 7274] 0 [[0]] = true := by
  decide +kernel

end KAM.LG00Cert
