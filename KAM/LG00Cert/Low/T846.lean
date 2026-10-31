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
public import KAM.LG00Cert.Low.D13
public import KAM.LG00Cert.Low.T841
public import KAM.LG00Cert.Low.T842
public import KAM.LG00Cert.Low.T843
public import KAM.LG00Cert.Low.T844
public import KAM.LG00Cert.Low.T845
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Low stage, module 846 (generated)

Pieces: Sv478 (decide), S478 (segment), Cvp479_0 (decide).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00LowSv_478 :
    partsSegOk lg00CkptLow lg00Jet.prog.ops lg00Cert.weight lg00Cert.cfgLow 478 2745 2772
      ![(chunksPart lg00Cert.weight 128 92 [lg00LowCh_p478_0_0, lg00LowCh_p478_0_1,
      lg00LowCh_p478_0_2, lg00LowCh_p478_0_3, lg00LowCh_p478_0_4, lg00LowCh_p478_0_5]), ([], 0),
      ([], 0), ([], 0)] = true := by
  decide +kernel

theorem lg00SegLow_478 :
    lg00CkptLow.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00Cert.cfgLow
      lg00Cert.piEnc 478 = true :=
  segOk_of_partsSegOk (C := lg00CkptLow) (n := 2) (ops := lg00Jet.prog.ops)
    (K := lg00Cert.emb) (wit := lg00Cert.wit) (W := lg00Cert.weight)
    (cfg := lg00Cert.cfgLow) (pe := lg00Cert.piEnc) (j := 478)
    (a := 2745) (b := 2772) (len := 2792)
    (G := ![[[0], [1], [2]], [[0]], [[0]], [[0]]])
    (R := ![(chunksPart lg00Cert.weight 128 92 [lg00LowCh_p478_0_0, lg00LowCh_p478_0_1,
      lg00LowCh_p478_0_2, lg00LowCh_p478_0_3, lg00LowCh_p478_0_4, lg00LowCh_p478_0_5]), ([], 0),
      ([], 0), ([], 0)])
    (by decide +kernel)
    (forall_fin4 lg00LowCv_p478_0 lg00LowCv_p478_1 lg00LowCv_p478_2 lg00LowCv_p478_3)
    (forall_fin4 (AllP.mem (AllP.cons lg00LowPg_p478_0_0 (AllP.cons lg00LowPg_p478_0_1 (AllP.cons
      lg00LowPg_p478_0_2 AllP.nil)))) (AllP.mem (AllP.cons lg00LowPg_p478_1_0 AllP.nil)) (AllP.mem
      (AllP.cons lg00LowPg_p478_2_0 AllP.nil)) (AllP.mem (AllP.cons lg00LowPg_p478_3_0 AllP.nil)))
    (forall_fin4 lg00LowPrt_p478_0 lg00LowPrt_p478_1 lg00LowPrt_p478_2 lg00LowPrt_p478_3)
    lg00LowSv_478

theorem lg00LowCv_p479_0 :
    coverOk lg00Cert.cfgLow [0, 2793] 0 [[0], [1], [2]] = true := by
  decide +kernel

end KAM.LG00Cert
