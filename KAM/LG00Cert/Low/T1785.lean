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
public import KAM.LG00Cert.Low.T1781
public import KAM.LG00Cert.Low.T1782
public import KAM.LG00Cert.Low.T1783
public import KAM.LG00Cert.Low.T1784
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Low stage, module 1785 (generated)

Pieces: Sv1112 (decide), S1112 (segment), Cvp1113_0 (decide), Gp1113_0_0 (group).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00LowSv_1112 :
    partsSegOk lg00CkptLow lg00Jet.prog.ops lg00Cert.weight lg00Cert.cfgLow 1112 2807 7205
      ![(chunksPart lg00Cert.weight 128 74 [lg00LowCh_p1112_0_0, lg00LowCh_p1112_0_1,
      lg00LowCh_p1112_0_2, lg00LowCh_p1112_0_3]), ([], 0), ([], 0), ([], 0)] = true := by
  decide +kernel

theorem lg00SegLow_1112 :
    lg00CkptLow.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00Cert.cfgLow
      lg00Cert.piEnc 1112 = true :=
  segOk_of_partsSegOk (C := lg00CkptLow) (n := 2) (ops := lg00Jet.prog.ops)
    (K := lg00Cert.emb) (wit := lg00Cert.wit) (W := lg00Cert.weight)
    (cfg := lg00Cert.cfgLow) (pe := lg00Cert.piEnc) (j := 1112)
    (a := 2807) (b := 7205) (len := 7247)
    (G := ![[[0], [1]], [[0]], [[0]], [[0]]])
    (R := ![(chunksPart lg00Cert.weight 128 74 [lg00LowCh_p1112_0_0, lg00LowCh_p1112_0_1,
      lg00LowCh_p1112_0_2, lg00LowCh_p1112_0_3]), ([], 0), ([], 0), ([], 0)])
    (by decide +kernel)
    (forall_fin4 lg00LowCv_p1112_0 lg00LowCv_p1112_1 lg00LowCv_p1112_2 lg00LowCv_p1112_3)
    (forall_fin4 (AllP.mem (AllP.cons lg00LowPg_p1112_0_0 (AllP.cons lg00LowPg_p1112_0_1
      AllP.nil))) (AllP.mem (AllP.cons lg00LowPg_p1112_1_0 AllP.nil)) (AllP.mem (AllP.cons
      lg00LowPg_p1112_2_0 AllP.nil)) (AllP.mem (AllP.cons lg00LowPg_p1112_3_0 AllP.nil)))
    (forall_fin4 lg00LowPrt_p1112_0 lg00LowPrt_p1112_1 lg00LowPrt_p1112_2 lg00LowPrt_p1112_3)
    lg00LowSv_1112

theorem lg00LowCv_p1113_0 :
    coverOk lg00Cert.cfgLow [0, 7248] 0 [[0]] = true := by
  decide +kernel

theorem lg00LowPg_p1113_0_0 :
    groupOk lg00Cert.cfgLow [0, 7248]
      ((lg00CkptLow.slotPair lg00Cert.weight 2808).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 7199).1.poly)
      0 [0] = true := by
  decide +kernel

end KAM.LG00Cert
