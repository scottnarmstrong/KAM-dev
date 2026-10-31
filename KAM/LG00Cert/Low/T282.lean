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
public import KAM.LG00Cert.Low.D4
public import KAM.LG00Cert.Low.D5
public import KAM.LG00Cert.Low.T278
public import KAM.LG00Cert.Low.T279
public import KAM.LG00Cert.Low.T280
public import KAM.LG00Cert.Low.T281
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Low stage, module 282 (generated)

Pieces: Rp153_3 (part), Sv153 (decide), S153 (segment), Cvp154_0 (decide).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00LowPrt_p153_3 :
    realPart lg00Cert.weight lg00Cert.cfgLow [0, 754]
      ((lg00CkptLow.slotPair lg00Cert.weight 406).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 730).1.poly)
      3 = some ([], 0) := by
  decide +kernel

theorem lg00LowSv_153 :
    partsSegOk lg00CkptLow lg00Jet.prog.ops lg00Cert.weight lg00Cert.cfgLow 153 406 730 ![([], 0),
      ([], 0), (chunksPart lg00Cert.weight 128 86 [lg00LowCh_p153_2_0, lg00LowCh_p153_2_1,
      lg00LowCh_p153_2_2, lg00LowCh_p153_2_3, lg00LowCh_p153_2_4, lg00LowCh_p153_2_5]), ([], 0)] =
      true := by
  decide +kernel

theorem lg00SegLow_153 :
    lg00CkptLow.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00Cert.cfgLow
      lg00Cert.piEnc 153 = true :=
  segOk_of_partsSegOk (C := lg00CkptLow) (n := 2) (ops := lg00Jet.prog.ops)
    (K := lg00Cert.emb) (wit := lg00Cert.wit) (W := lg00Cert.weight)
    (cfg := lg00Cert.cfgLow) (pe := lg00Cert.piEnc) (j := 153)
    (a := 406) (b := 730) (len := 754)
    (G := ![[[0]], [[0]], [[0], [1], [2]], [[0]]])
    (R := ![([], 0), ([], 0), (chunksPart lg00Cert.weight 128 86 [lg00LowCh_p153_2_0,
      lg00LowCh_p153_2_1, lg00LowCh_p153_2_2, lg00LowCh_p153_2_3, lg00LowCh_p153_2_4,
      lg00LowCh_p153_2_5]), ([], 0)])
    (by decide +kernel)
    (forall_fin4 lg00LowCv_p153_0 lg00LowCv_p153_1 lg00LowCv_p153_2 lg00LowCv_p153_3)
    (forall_fin4 (AllP.mem (AllP.cons lg00LowPg_p153_0_0 AllP.nil)) (AllP.mem (AllP.cons
      lg00LowPg_p153_1_0 AllP.nil)) (AllP.mem (AllP.cons lg00LowPg_p153_2_0 (AllP.cons
      lg00LowPg_p153_2_1 (AllP.cons lg00LowPg_p153_2_2 AllP.nil)))) (AllP.mem (AllP.cons
      lg00LowPg_p153_3_0 AllP.nil)))
    (forall_fin4 lg00LowPrt_p153_0 lg00LowPrt_p153_1 lg00LowPrt_p153_2 lg00LowPrt_p153_3)
    lg00LowSv_153

theorem lg00LowCv_p154_0 :
    coverOk lg00Cert.cfgLow [0, 755] 0 [[0]] = true := by
  decide +kernel

end KAM.LG00Cert
