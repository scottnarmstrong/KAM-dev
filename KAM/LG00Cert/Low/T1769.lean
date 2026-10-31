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
public import KAM.LG00Cert.Low.D26
public import KAM.LG00Cert.Low.T1765
public import KAM.LG00Cert.Low.T1766
public import KAM.LG00Cert.Low.T1767
public import KAM.LG00Cert.Low.T1768
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Low stage, module 1769 (generated)

Pieces: Sv1106 (decide), S1106 (segment), S1107 (segment), Cvp1108_0 (decide).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00LowSv_1106 :
    partsSegOk lg00CkptLow lg00Jet.prog.ops lg00Cert.weight lg00Cert.cfgLow 1106 2807 7203 ![([],
      0), ([], 0), (chunksPart lg00Cert.weight 128 78 [lg00LowCh_p1106_2_0, lg00LowCh_p1106_2_1,
      lg00LowCh_p1106_2_2, lg00LowCh_p1106_2_3, lg00LowCh_p1106_2_4]), ([], 0)] = true := by
  decide +kernel

theorem lg00SegLow_1106 :
    lg00CkptLow.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00Cert.cfgLow
      lg00Cert.piEnc 1106 = true :=
  segOk_of_partsSegOk (C := lg00CkptLow) (n := 2) (ops := lg00Jet.prog.ops)
    (K := lg00Cert.emb) (wit := lg00Cert.wit) (W := lg00Cert.weight)
    (cfg := lg00Cert.cfgLow) (pe := lg00Cert.piEnc) (j := 1106)
    (a := 2807) (b := 7203) (len := 7241)
    (G := ![[[0]], [[0]], [[0], [1]], [[0]]])
    (R := ![([], 0), ([], 0), (chunksPart lg00Cert.weight 128 78 [lg00LowCh_p1106_2_0,
      lg00LowCh_p1106_2_1, lg00LowCh_p1106_2_2, lg00LowCh_p1106_2_3, lg00LowCh_p1106_2_4]), ([],
      0)])
    (by decide +kernel)
    (forall_fin4 lg00LowCv_p1106_0 lg00LowCv_p1106_1 lg00LowCv_p1106_2 lg00LowCv_p1106_3)
    (forall_fin4 (AllP.mem (AllP.cons lg00LowPg_p1106_0_0 AllP.nil)) (AllP.mem (AllP.cons
      lg00LowPg_p1106_1_0 AllP.nil)) (AllP.mem (AllP.cons lg00LowPg_p1106_2_0 (AllP.cons
      lg00LowPg_p1106_2_1 AllP.nil))) (AllP.mem (AllP.cons lg00LowPg_p1106_3_0 AllP.nil)))
    (forall_fin4 lg00LowPrt_p1106_0 lg00LowPrt_p1106_1 lg00LowPrt_p1106_2 lg00LowPrt_p1106_3)
    lg00LowSv_1106

theorem lg00SegLow_1107 :
    lg00CkptLow.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00Cert.cfgLow
      lg00Cert.piEnc 1107 = true := by
  rw [segOk_eq_fast]
  decide +kernel

theorem lg00LowCv_p1108_0 :
    coverOk lg00Cert.cfgLow [0, 7243] 0 [[0]] = true := by
  decide +kernel

end KAM.LG00Cert
