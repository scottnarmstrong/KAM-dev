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
public import KAM.LG00Cert.Low.T1801
public import KAM.LG00Cert.Low.T1802
public import KAM.LG00Cert.Low.T1803
public import KAM.LG00Cert.Low.T1804
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Low stage, module 1805 (generated)

Pieces: Sv1119 (decide), S1119 (segment), Cvp1120_0 (decide), Gp1120_0_0 (group).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00LowSv_1119 :
    partsSegOk lg00CkptLow lg00Jet.prog.ops lg00Cert.weight lg00Cert.cfgLow 1119 2808 7198 ![([],
      0), ([], 0), (chunksPart lg00Cert.weight 128 75 [lg00LowCh_p1119_2_0, lg00LowCh_p1119_2_1,
      lg00LowCh_p1119_2_2, lg00LowCh_p1119_2_3]), ([], 0)] = true := by
  decide +kernel

theorem lg00SegLow_1119 :
    lg00CkptLow.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00Cert.cfgLow
      lg00Cert.piEnc 1119 = true :=
  segOk_of_partsSegOk (C := lg00CkptLow) (n := 2) (ops := lg00Jet.prog.ops)
    (K := lg00Cert.emb) (wit := lg00Cert.wit) (W := lg00Cert.weight)
    (cfg := lg00Cert.cfgLow) (pe := lg00Cert.piEnc) (j := 1119)
    (a := 2808) (b := 7198) (len := 7254)
    (G := ![[[0]], [[0]], [[0], [1]], [[0]]])
    (R := ![([], 0), ([], 0), (chunksPart lg00Cert.weight 128 75 [lg00LowCh_p1119_2_0,
      lg00LowCh_p1119_2_1, lg00LowCh_p1119_2_2, lg00LowCh_p1119_2_3]), ([], 0)])
    (by decide +kernel)
    (forall_fin4 lg00LowCv_p1119_0 lg00LowCv_p1119_1 lg00LowCv_p1119_2 lg00LowCv_p1119_3)
    (forall_fin4 (AllP.mem (AllP.cons lg00LowPg_p1119_0_0 AllP.nil)) (AllP.mem (AllP.cons
      lg00LowPg_p1119_1_0 AllP.nil)) (AllP.mem (AllP.cons lg00LowPg_p1119_2_0 (AllP.cons
      lg00LowPg_p1119_2_1 AllP.nil))) (AllP.mem (AllP.cons lg00LowPg_p1119_3_0 AllP.nil)))
    (forall_fin4 lg00LowPrt_p1119_0 lg00LowPrt_p1119_1 lg00LowPrt_p1119_2 lg00LowPrt_p1119_3)
    lg00LowSv_1119

theorem lg00LowCv_p1120_0 :
    coverOk lg00Cert.cfgLow [0, 7255] 0 [[0]] = true := by
  decide +kernel

theorem lg00LowPg_p1120_0_0 :
    groupOk lg00Cert.cfgLow [0, 7255]
      ((lg00CkptLow.slotPair lg00Cert.weight 2807).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 7207).1.poly)
      0 [0] = true := by
  decide +kernel

end KAM.LG00Cert
