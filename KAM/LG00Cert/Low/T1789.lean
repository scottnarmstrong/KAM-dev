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
public import KAM.LG00Cert.Low.T1785
public import KAM.LG00Cert.Low.T1786
public import KAM.LG00Cert.Low.T1787
public import KAM.LG00Cert.Low.T1788
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Low stage, module 1789 (generated)

Pieces: Sv1113 (decide), S1113 (segment), Cvp1114_0 (decide), Gp1114_0_0 (group).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00LowSv_1113 :
    partsSegOk lg00CkptLow lg00Jet.prog.ops lg00Cert.weight lg00Cert.cfgLow 1113 2808 7199 ![([],
      0), ([], 0), (chunksPart lg00Cert.weight 128 75 [lg00LowCh_p1113_2_0, lg00LowCh_p1113_2_1,
      lg00LowCh_p1113_2_2, lg00LowCh_p1113_2_3]), ([], 0)] = true := by
  decide +kernel

theorem lg00SegLow_1113 :
    lg00CkptLow.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00Cert.cfgLow
      lg00Cert.piEnc 1113 = true :=
  segOk_of_partsSegOk (C := lg00CkptLow) (n := 2) (ops := lg00Jet.prog.ops)
    (K := lg00Cert.emb) (wit := lg00Cert.wit) (W := lg00Cert.weight)
    (cfg := lg00Cert.cfgLow) (pe := lg00Cert.piEnc) (j := 1113)
    (a := 2808) (b := 7199) (len := 7248)
    (G := ![[[0]], [[0]], [[0], [1]], [[0]]])
    (R := ![([], 0), ([], 0), (chunksPart lg00Cert.weight 128 75 [lg00LowCh_p1113_2_0,
      lg00LowCh_p1113_2_1, lg00LowCh_p1113_2_2, lg00LowCh_p1113_2_3]), ([], 0)])
    (by decide +kernel)
    (forall_fin4 lg00LowCv_p1113_0 lg00LowCv_p1113_1 lg00LowCv_p1113_2 lg00LowCv_p1113_3)
    (forall_fin4 (AllP.mem (AllP.cons lg00LowPg_p1113_0_0 AllP.nil)) (AllP.mem (AllP.cons
      lg00LowPg_p1113_1_0 AllP.nil)) (AllP.mem (AllP.cons lg00LowPg_p1113_2_0 (AllP.cons
      lg00LowPg_p1113_2_1 AllP.nil))) (AllP.mem (AllP.cons lg00LowPg_p1113_3_0 AllP.nil)))
    (forall_fin4 lg00LowPrt_p1113_0 lg00LowPrt_p1113_1 lg00LowPrt_p1113_2 lg00LowPrt_p1113_3)
    lg00LowSv_1113

theorem lg00LowCv_p1114_0 :
    coverOk lg00Cert.cfgLow [0, 7249] 0 [[0]] = true := by
  decide +kernel

theorem lg00LowPg_p1114_0_0 :
    groupOk lg00Cert.cfgLow [0, 7249]
      ((lg00CkptLow.slotPair lg00Cert.weight 2807).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 7206).1.poly)
      0 [0] = true := by
  decide +kernel

end KAM.LG00Cert
