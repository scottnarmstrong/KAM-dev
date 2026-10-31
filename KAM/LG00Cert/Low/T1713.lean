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
public import KAM.LG00Cert.Low.T1709
public import KAM.LG00Cert.Low.T1710
public import KAM.LG00Cert.Low.T1711
public import KAM.LG00Cert.Low.T1712
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Low stage, module 1713 (generated)

Pieces: Sv1088 (decide), S1088 (segment), Cvp1089_0 (decide), Gp1089_0_0 (group).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00LowSv_1088 :
    partsSegOk lg00CkptLow lg00Jet.prog.ops lg00Cert.weight lg00Cert.cfgLow 1088 6350 7149
      ![(chunksPart lg00Cert.weight 128 63 [lg00LowCh_p1088_0_0, lg00LowCh_p1088_0_1,
      lg00LowCh_p1088_0_2]), ([], 0), ([], 0), ([], 0)] = true := by
  decide +kernel

theorem lg00SegLow_1088 :
    lg00CkptLow.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00Cert.cfgLow
      lg00Cert.piEnc 1088 = true :=
  segOk_of_partsSegOk (C := lg00CkptLow) (n := 2) (ops := lg00Jet.prog.ops)
    (K := lg00Cert.emb) (wit := lg00Cert.wit) (W := lg00Cert.weight)
    (cfg := lg00Cert.cfgLow) (pe := lg00Cert.piEnc) (j := 1088)
    (a := 6350) (b := 7149) (len := 7166)
    (G := ![[[0], [1]], [[0]], [[0]], [[0]]])
    (R := ![(chunksPart lg00Cert.weight 128 63 [lg00LowCh_p1088_0_0, lg00LowCh_p1088_0_1,
      lg00LowCh_p1088_0_2]), ([], 0), ([], 0), ([], 0)])
    (by decide +kernel)
    (forall_fin4 lg00LowCv_p1088_0 lg00LowCv_p1088_1 lg00LowCv_p1088_2 lg00LowCv_p1088_3)
    (forall_fin4 (AllP.mem (AllP.cons lg00LowPg_p1088_0_0 (AllP.cons lg00LowPg_p1088_0_1
      AllP.nil))) (AllP.mem (AllP.cons lg00LowPg_p1088_1_0 AllP.nil)) (AllP.mem (AllP.cons
      lg00LowPg_p1088_2_0 AllP.nil)) (AllP.mem (AllP.cons lg00LowPg_p1088_3_0 AllP.nil)))
    (forall_fin4 lg00LowPrt_p1088_0 lg00LowPrt_p1088_1 lg00LowPrt_p1088_2 lg00LowPrt_p1088_3)
    lg00LowSv_1088

theorem lg00LowCv_p1089_0 :
    coverOk lg00Cert.cfgLow [0, 7167] 0 [[0]] = true := by
  decide +kernel

theorem lg00LowPg_p1089_0_0 :
    groupOk lg00Cert.cfgLow [0, 7167]
      ((lg00CkptLow.slotPair lg00Cert.weight 6353).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 7145).1.poly)
      0 [0] = true := by
  decide +kernel

end KAM.LG00Cert
