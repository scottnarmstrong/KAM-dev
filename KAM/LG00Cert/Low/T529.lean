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
public import KAM.LG00Cert.Low.D8
public import KAM.LG00Cert.Low.T524
public import KAM.LG00Cert.Low.T525
public import KAM.LG00Cert.Low.T526
public import KAM.LG00Cert.Low.T527
public import KAM.LG00Cert.Low.T528
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Low stage, module 529 (generated)

Pieces: Sv303 (decide), S303 (segment), Cvp304_0 (decide).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00LowSv_303 :
    partsSegOk lg00CkptLow lg00Jet.prog.ops lg00Cert.weight lg00Cert.cfgLow 303 1653 1725
      ![(chunksPart lg00Cert.weight 128 87 [lg00LowCh_p303_0_0, lg00LowCh_p303_0_1,
      lg00LowCh_p303_0_2, lg00LowCh_p303_0_3, lg00LowCh_p303_0_4, lg00LowCh_p303_0_5]), ([], 0),
      ([], 0), ([], 0)] = true := by
  decide +kernel

theorem lg00SegLow_303 :
    lg00CkptLow.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00Cert.cfgLow
      lg00Cert.piEnc 303 = true :=
  segOk_of_partsSegOk (C := lg00CkptLow) (n := 2) (ops := lg00Jet.prog.ops)
    (K := lg00Cert.emb) (wit := lg00Cert.wit) (W := lg00Cert.weight)
    (cfg := lg00Cert.cfgLow) (pe := lg00Cert.piEnc) (j := 303)
    (a := 1653) (b := 1725) (len := 1731)
    (G := ![[[0], [1], [2]], [[0]], [[0]], [[0]]])
    (R := ![(chunksPart lg00Cert.weight 128 87 [lg00LowCh_p303_0_0, lg00LowCh_p303_0_1,
      lg00LowCh_p303_0_2, lg00LowCh_p303_0_3, lg00LowCh_p303_0_4, lg00LowCh_p303_0_5]), ([], 0),
      ([], 0), ([], 0)])
    (by decide +kernel)
    (forall_fin4 lg00LowCv_p303_0 lg00LowCv_p303_1 lg00LowCv_p303_2 lg00LowCv_p303_3)
    (forall_fin4 (AllP.mem (AllP.cons lg00LowPg_p303_0_0 (AllP.cons lg00LowPg_p303_0_1 (AllP.cons
      lg00LowPg_p303_0_2 AllP.nil)))) (AllP.mem (AllP.cons lg00LowPg_p303_1_0 AllP.nil)) (AllP.mem
      (AllP.cons lg00LowPg_p303_2_0 AllP.nil)) (AllP.mem (AllP.cons lg00LowPg_p303_3_0 AllP.nil)))
    (forall_fin4 lg00LowPrt_p303_0 lg00LowPrt_p303_1 lg00LowPrt_p303_2 lg00LowPrt_p303_3)
    lg00LowSv_303

theorem lg00LowCv_p304_0 :
    coverOk lg00Cert.cfgLow [0, 1732] 0 [[0], [1]] = true := by
  decide +kernel

end KAM.LG00Cert
