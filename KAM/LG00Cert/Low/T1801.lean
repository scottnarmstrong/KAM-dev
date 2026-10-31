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
public import KAM.LG00Cert.Low.T1797
public import KAM.LG00Cert.Low.T1798
public import KAM.LG00Cert.Low.T1799
public import KAM.LG00Cert.Low.T1800
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Low stage, module 1801 (generated)

Pieces: Sv1117 (decide), S1117 (segment), S1118 (segment), Cvp1119_0 (decide).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00LowSv_1117 :
    partsSegOk lg00CkptLow lg00Jet.prog.ops lg00Cert.weight lg00Cert.cfgLow 1117 2807 6303 ![([],
      0), ([], 0), (chunksPart lg00Cert.weight 128 76 [lg00LowCh_p1117_2_0, lg00LowCh_p1117_2_1,
      lg00LowCh_p1117_2_2, lg00LowCh_p1117_2_3]), ([], 0)] = true := by
  decide +kernel

theorem lg00SegLow_1117 :
    lg00CkptLow.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00Cert.cfgLow
      lg00Cert.piEnc 1117 = true :=
  segOk_of_partsSegOk (C := lg00CkptLow) (n := 2) (ops := lg00Jet.prog.ops)
    (K := lg00Cert.emb) (wit := lg00Cert.wit) (W := lg00Cert.weight)
    (cfg := lg00Cert.cfgLow) (pe := lg00Cert.piEnc) (j := 1117)
    (a := 2807) (b := 6303) (len := 7252)
    (G := ![[[0]], [[0]], [[0], [1]], [[0]]])
    (R := ![([], 0), ([], 0), (chunksPart lg00Cert.weight 128 76 [lg00LowCh_p1117_2_0,
      lg00LowCh_p1117_2_1, lg00LowCh_p1117_2_2, lg00LowCh_p1117_2_3]), ([], 0)])
    (by decide +kernel)
    (forall_fin4 lg00LowCv_p1117_0 lg00LowCv_p1117_1 lg00LowCv_p1117_2 lg00LowCv_p1117_3)
    (forall_fin4 (AllP.mem (AllP.cons lg00LowPg_p1117_0_0 AllP.nil)) (AllP.mem (AllP.cons
      lg00LowPg_p1117_1_0 AllP.nil)) (AllP.mem (AllP.cons lg00LowPg_p1117_2_0 (AllP.cons
      lg00LowPg_p1117_2_1 AllP.nil))) (AllP.mem (AllP.cons lg00LowPg_p1117_3_0 AllP.nil)))
    (forall_fin4 lg00LowPrt_p1117_0 lg00LowPrt_p1117_1 lg00LowPrt_p1117_2 lg00LowPrt_p1117_3)
    lg00LowSv_1117

theorem lg00SegLow_1118 :
    lg00CkptLow.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00Cert.cfgLow
      lg00Cert.piEnc 1118 = true := by
  rw [segOk_eq_fast]
  decide +kernel

theorem lg00LowCv_p1119_0 :
    coverOk lg00Cert.cfgLow [0, 7254] 0 [[0]] = true := by
  decide +kernel

end KAM.LG00Cert
