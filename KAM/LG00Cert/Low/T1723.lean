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
public import KAM.LG00Cert.Low.T1718
public import KAM.LG00Cert.Low.T1719
public import KAM.LG00Cert.Low.T1720
public import KAM.LG00Cert.Low.T1721
public import KAM.LG00Cert.Low.T1722
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Low stage, module 1723 (generated)

Pieces: Sv1090 (decide), S1090 (segment), Cvp1091_0 (decide), Gp1091_0_0 (group).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00LowSv_1090 :
    partsSegOk lg00CkptLow lg00Jet.prog.ops lg00Cert.weight lg00Cert.cfgLow 1090 6353 7144 ![([],
      0), ([], 0), (chunksPart lg00Cert.weight 128 87 [lg00LowCh_p1090_2_0, lg00LowCh_p1090_2_1,
      lg00LowCh_p1090_2_2, lg00LowCh_p1090_2_3, lg00LowCh_p1090_2_4, lg00LowCh_p1090_2_5]), ([],
      0)] = true := by
  decide +kernel

theorem lg00SegLow_1090 :
    lg00CkptLow.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00Cert.cfgLow
      lg00Cert.piEnc 1090 = true :=
  segOk_of_partsSegOk (C := lg00CkptLow) (n := 2) (ops := lg00Jet.prog.ops)
    (K := lg00Cert.emb) (wit := lg00Cert.wit) (W := lg00Cert.weight)
    (cfg := lg00Cert.cfgLow) (pe := lg00Cert.piEnc) (j := 1090)
    (a := 6353) (b := 7144) (len := 7168)
    (G := ![[[0]], [[0]], [[0], [1], [2]], [[0]]])
    (R := ![([], 0), ([], 0), (chunksPart lg00Cert.weight 128 87 [lg00LowCh_p1090_2_0,
      lg00LowCh_p1090_2_1, lg00LowCh_p1090_2_2, lg00LowCh_p1090_2_3, lg00LowCh_p1090_2_4,
      lg00LowCh_p1090_2_5]), ([], 0)])
    (by decide +kernel)
    (forall_fin4 lg00LowCv_p1090_0 lg00LowCv_p1090_1 lg00LowCv_p1090_2 lg00LowCv_p1090_3)
    (forall_fin4 (AllP.mem (AllP.cons lg00LowPg_p1090_0_0 AllP.nil)) (AllP.mem (AllP.cons
      lg00LowPg_p1090_1_0 AllP.nil)) (AllP.mem (AllP.cons lg00LowPg_p1090_2_0 (AllP.cons
      lg00LowPg_p1090_2_1 (AllP.cons lg00LowPg_p1090_2_2 AllP.nil)))) (AllP.mem (AllP.cons
      lg00LowPg_p1090_3_0 AllP.nil)))
    (forall_fin4 lg00LowPrt_p1090_0 lg00LowPrt_p1090_1 lg00LowPrt_p1090_2 lg00LowPrt_p1090_3)
    lg00LowSv_1090

theorem lg00LowCv_p1091_0 :
    coverOk lg00Cert.cfgLow [0, 7169] 0 [[0]] = true := by
  decide +kernel

theorem lg00LowPg_p1091_0_0 :
    groupOk lg00Cert.cfgLow [0, 7169]
      ((lg00CkptLow.slotPair lg00Cert.weight 6353).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 7145).1.poly)
      0 [0] = true := by
  decide +kernel

end KAM.LG00Cert
