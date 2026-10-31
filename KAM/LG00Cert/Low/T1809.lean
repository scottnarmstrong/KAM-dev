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
public import KAM.LG00Cert.Low.D26
public import KAM.LG00Cert.Low.D27
public import KAM.LG00Cert.Low.T1805
public import KAM.LG00Cert.Low.T1806
public import KAM.LG00Cert.Low.T1807
public import KAM.LG00Cert.Low.T1808
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Low stage, module 1809 (generated)

Pieces: Sv1120 (decide), S1120 (segment), S1121 (segment), Cvp1122_0 (decide).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00LowSv_1120 :
    partsSegOk lg00CkptLow lg00Jet.prog.ops lg00Cert.weight lg00Cert.cfgLow 1120 2807 7207 ![([],
      0), ([], 0), (chunksPart lg00Cert.weight 128 78 [lg00LowCh_p1120_2_0, lg00LowCh_p1120_2_1,
      lg00LowCh_p1120_2_2, lg00LowCh_p1120_2_3, lg00LowCh_p1120_2_4]), ([], 0)] = true := by
  decide +kernel

theorem lg00SegLow_1120 :
    lg00CkptLow.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00Cert.cfgLow
      lg00Cert.piEnc 1120 = true :=
  segOk_of_partsSegOk (C := lg00CkptLow) (n := 2) (ops := lg00Jet.prog.ops)
    (K := lg00Cert.emb) (wit := lg00Cert.wit) (W := lg00Cert.weight)
    (cfg := lg00Cert.cfgLow) (pe := lg00Cert.piEnc) (j := 1120)
    (a := 2807) (b := 7207) (len := 7255)
    (G := ![[[0]], [[0]], [[0], [1]], [[0]]])
    (R := ![([], 0), ([], 0), (chunksPart lg00Cert.weight 128 78 [lg00LowCh_p1120_2_0,
      lg00LowCh_p1120_2_1, lg00LowCh_p1120_2_2, lg00LowCh_p1120_2_3, lg00LowCh_p1120_2_4]), ([],
      0)])
    (by decide +kernel)
    (forall_fin4 lg00LowCv_p1120_0 lg00LowCv_p1120_1 lg00LowCv_p1120_2 lg00LowCv_p1120_3)
    (forall_fin4 (AllP.mem (AllP.cons lg00LowPg_p1120_0_0 AllP.nil)) (AllP.mem (AllP.cons
      lg00LowPg_p1120_1_0 AllP.nil)) (AllP.mem (AllP.cons lg00LowPg_p1120_2_0 (AllP.cons
      lg00LowPg_p1120_2_1 AllP.nil))) (AllP.mem (AllP.cons lg00LowPg_p1120_3_0 AllP.nil)))
    (forall_fin4 lg00LowPrt_p1120_0 lg00LowPrt_p1120_1 lg00LowPrt_p1120_2 lg00LowPrt_p1120_3)
    lg00LowSv_1120

theorem lg00SegLow_1121 :
    lg00CkptLow.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00Cert.cfgLow
      lg00Cert.piEnc 1121 = true := by
  rw [segOk_eq_fast]
  decide +kernel

theorem lg00LowCv_p1122_0 :
    coverOk lg00Cert.cfgLow [0, 7257] 0 [[0]] = true := by
  decide +kernel

end KAM.LG00Cert
