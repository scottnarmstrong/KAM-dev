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
public import KAM.LG00Cert.Low.D7
public import KAM.LG00Cert.Low.T470
public import KAM.LG00Cert.Low.T471
public import KAM.LG00Cert.Low.T472
public import KAM.LG00Cert.Low.T473
public import KAM.LG00Cert.Low.T474
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Low stage, module 475 (generated)

Pieces: Sv277 (decide), S277 (segment), Cvp278_0 (decide), Gp278_0_0 (group).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00LowSv_277 :
    partsSegOk lg00CkptLow lg00Jet.prog.ops lg00Cert.weight lg00Cert.cfgLow 277 852 1485
      ![(chunksPart lg00Cert.weight 128 87 [lg00LowCh_p277_0_0, lg00LowCh_p277_0_1,
      lg00LowCh_p277_0_2, lg00LowCh_p277_0_3, lg00LowCh_p277_0_4, lg00LowCh_p277_0_5]), ([], 0),
      ([], 0), ([], 0)] = true := by
  decide +kernel

theorem lg00SegLow_277 :
    lg00CkptLow.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00Cert.cfgLow
      lg00Cert.piEnc 277 = true :=
  segOk_of_partsSegOk (C := lg00CkptLow) (n := 2) (ops := lg00Jet.prog.ops)
    (K := lg00Cert.emb) (wit := lg00Cert.wit) (W := lg00Cert.weight)
    (cfg := lg00Cert.cfgLow) (pe := lg00Cert.piEnc) (j := 277)
    (a := 852) (b := 1485) (len := 1515)
    (G := ![[[0], [1], [2]], [[0]], [[0]], [[0]]])
    (R := ![(chunksPart lg00Cert.weight 128 87 [lg00LowCh_p277_0_0, lg00LowCh_p277_0_1,
      lg00LowCh_p277_0_2, lg00LowCh_p277_0_3, lg00LowCh_p277_0_4, lg00LowCh_p277_0_5]), ([], 0),
      ([], 0), ([], 0)])
    (by decide +kernel)
    (forall_fin4 lg00LowCv_p277_0 lg00LowCv_p277_1 lg00LowCv_p277_2 lg00LowCv_p277_3)
    (forall_fin4 (AllP.mem (AllP.cons lg00LowPg_p277_0_0 (AllP.cons lg00LowPg_p277_0_1 (AllP.cons
      lg00LowPg_p277_0_2 AllP.nil)))) (AllP.mem (AllP.cons lg00LowPg_p277_1_0 AllP.nil)) (AllP.mem
      (AllP.cons lg00LowPg_p277_2_0 AllP.nil)) (AllP.mem (AllP.cons lg00LowPg_p277_3_0 AllP.nil)))
    (forall_fin4 lg00LowPrt_p277_0 lg00LowPrt_p277_1 lg00LowPrt_p277_2 lg00LowPrt_p277_3)
    lg00LowSv_277

theorem lg00LowCv_p278_0 :
    coverOk lg00Cert.cfgLow [0, 1516] 0 [[0]] = true := by
  decide +kernel

theorem lg00LowPg_p278_0_0 :
    groupOk lg00Cert.cfgLow [0, 1516]
      ((lg00CkptLow.slotPair lg00Cert.weight 851).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 1486).1.poly)
      0 [0] = true := by
  decide +kernel

end KAM.LG00Cert
