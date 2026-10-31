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
public import KAM.LG00Cert.Low.T1773
public import KAM.LG00Cert.Low.T1774
public import KAM.LG00Cert.Low.T1775
public import KAM.LG00Cert.Low.T1776
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Low stage, module 1777 (generated)

Pieces: Sv1109 (decide), S1109 (segment), S1110 (segment), Cvp1111_0 (decide).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00LowSv_1109 :
    partsSegOk lg00CkptLow lg00Jet.prog.ops lg00Cert.weight lg00Cert.cfgLow 1109 2807 6299 ![([],
      0), ([], 0), (chunksPart lg00Cert.weight 128 76 [lg00LowCh_p1109_2_0, lg00LowCh_p1109_2_1,
      lg00LowCh_p1109_2_2, lg00LowCh_p1109_2_3]), ([], 0)] = true := by
  decide +kernel

theorem lg00SegLow_1109 :
    lg00CkptLow.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00Cert.cfgLow
      lg00Cert.piEnc 1109 = true :=
  segOk_of_partsSegOk (C := lg00CkptLow) (n := 2) (ops := lg00Jet.prog.ops)
    (K := lg00Cert.emb) (wit := lg00Cert.wit) (W := lg00Cert.weight)
    (cfg := lg00Cert.cfgLow) (pe := lg00Cert.piEnc) (j := 1109)
    (a := 2807) (b := 6299) (len := 7244)
    (G := ![[[0]], [[0]], [[0], [1]], [[0]]])
    (R := ![([], 0), ([], 0), (chunksPart lg00Cert.weight 128 76 [lg00LowCh_p1109_2_0,
      lg00LowCh_p1109_2_1, lg00LowCh_p1109_2_2, lg00LowCh_p1109_2_3]), ([], 0)])
    (by decide +kernel)
    (forall_fin4 lg00LowCv_p1109_0 lg00LowCv_p1109_1 lg00LowCv_p1109_2 lg00LowCv_p1109_3)
    (forall_fin4 (AllP.mem (AllP.cons lg00LowPg_p1109_0_0 AllP.nil)) (AllP.mem (AllP.cons
      lg00LowPg_p1109_1_0 AllP.nil)) (AllP.mem (AllP.cons lg00LowPg_p1109_2_0 (AllP.cons
      lg00LowPg_p1109_2_1 AllP.nil))) (AllP.mem (AllP.cons lg00LowPg_p1109_3_0 AllP.nil)))
    (forall_fin4 lg00LowPrt_p1109_0 lg00LowPrt_p1109_1 lg00LowPrt_p1109_2 lg00LowPrt_p1109_3)
    lg00LowSv_1109

theorem lg00SegLow_1110 :
    lg00CkptLow.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00Cert.cfgLow
      lg00Cert.piEnc 1110 = true := by
  rw [segOk_eq_fast]
  decide +kernel

theorem lg00LowCv_p1111_0 :
    coverOk lg00Cert.cfgLow [0, 7246] 0 [[0], [1]] = true := by
  decide +kernel

end KAM.LG00Cert
