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
public import KAM.LG00Cert.Low.D28
public import KAM.LG00Cert.Low.T1849
public import KAM.LG00Cert.Low.T1850
public import KAM.LG00Cert.Low.T1851
public import KAM.LG00Cert.Low.T1852
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Low stage, module 1853 (generated)

Pieces: Sv1137 (decide), S1137 (segment), Cvp1138_0 (decide), Gp1138_0_0 (group).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00LowSv_1137 :
    partsSegOk lg00CkptLow lg00Jet.prog.ops lg00Cert.weight lg00Cert.cfgLow 1137 2809 7198 ![([],
      0), ([], 0), (chunksPart lg00Cert.weight 128 78 [lg00LowCh_p1137_2_0, lg00LowCh_p1137_2_1,
      lg00LowCh_p1137_2_2, lg00LowCh_p1137_2_3, lg00LowCh_p1137_2_4]), ([], 0)] = true := by
  decide +kernel

theorem lg00SegLow_1137 :
    lg00CkptLow.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00Cert.cfgLow
      lg00Cert.piEnc 1137 = true :=
  segOk_of_partsSegOk (C := lg00CkptLow) (n := 2) (ops := lg00Jet.prog.ops)
    (K := lg00Cert.emb) (wit := lg00Cert.wit) (W := lg00Cert.weight)
    (cfg := lg00Cert.cfgLow) (pe := lg00Cert.piEnc) (j := 1137)
    (a := 2809) (b := 7198) (len := 7274)
    (G := ![[[0]], [[0]], [[0], [1]], [[0]]])
    (R := ![([], 0), ([], 0), (chunksPart lg00Cert.weight 128 78 [lg00LowCh_p1137_2_0,
      lg00LowCh_p1137_2_1, lg00LowCh_p1137_2_2, lg00LowCh_p1137_2_3, lg00LowCh_p1137_2_4]), ([],
      0)])
    (by decide +kernel)
    (forall_fin4 lg00LowCv_p1137_0 lg00LowCv_p1137_1 lg00LowCv_p1137_2 lg00LowCv_p1137_3)
    (forall_fin4 (AllP.mem (AllP.cons lg00LowPg_p1137_0_0 AllP.nil)) (AllP.mem (AllP.cons
      lg00LowPg_p1137_1_0 AllP.nil)) (AllP.mem (AllP.cons lg00LowPg_p1137_2_0 (AllP.cons
      lg00LowPg_p1137_2_1 AllP.nil))) (AllP.mem (AllP.cons lg00LowPg_p1137_3_0 AllP.nil)))
    (forall_fin4 lg00LowPrt_p1137_0 lg00LowPrt_p1137_1 lg00LowPrt_p1137_2 lg00LowPrt_p1137_3)
    lg00LowSv_1137

theorem lg00LowCv_p1138_0 :
    coverOk lg00Cert.cfgLow [0, 7275] 0 [[0]] = true := by
  decide +kernel

theorem lg00LowPg_p1138_0_0 :
    groupOk lg00Cert.cfgLow [0, 7275]
      ((lg00CkptLow.slotPair lg00Cert.weight 2807).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 6306).1.poly)
      0 [0] = true := by
  decide +kernel

end KAM.LG00Cert
