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
public import KAM.LG00Cert.Low.T434
public import KAM.LG00Cert.Low.T435
public import KAM.LG00Cert.Low.T436
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Low stage, module 437 (generated)

Pieces: Rp267_3 (part), Sv267 (decide), S267 (segment), Cvp268_0 (decide).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00LowPrt_p267_3 :
    realPart lg00Cert.weight lg00Cert.cfgLow [0, 1505]
      ((lg00CkptLow.slotPair lg00Cert.weight 849).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 1488).1.poly)
      3 = some ([], 0) := by
  decide +kernel

theorem lg00LowSv_267 :
    partsSegOk lg00CkptLow lg00Jet.prog.ops lg00Cert.weight lg00Cert.cfgLow 267 849 1488
      ![(chunksPart lg00Cert.weight 128 57 [lg00LowCh_p267_0_0, lg00LowCh_p267_0_1,
      lg00LowCh_p267_0_2]), ([], 0), ([], 0), ([], 0)] = true := by
  decide +kernel

theorem lg00SegLow_267 :
    lg00CkptLow.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00Cert.cfgLow
      lg00Cert.piEnc 267 = true :=
  segOk_of_partsSegOk (C := lg00CkptLow) (n := 2) (ops := lg00Jet.prog.ops)
    (K := lg00Cert.emb) (wit := lg00Cert.wit) (W := lg00Cert.weight)
    (cfg := lg00Cert.cfgLow) (pe := lg00Cert.piEnc) (j := 267)
    (a := 849) (b := 1488) (len := 1505)
    (G := ![[[0], [1]], [[0]], [[0]], [[0]]])
    (R := ![(chunksPart lg00Cert.weight 128 57 [lg00LowCh_p267_0_0, lg00LowCh_p267_0_1,
      lg00LowCh_p267_0_2]), ([], 0), ([], 0), ([], 0)])
    (by decide +kernel)
    (forall_fin4 lg00LowCv_p267_0 lg00LowCv_p267_1 lg00LowCv_p267_2 lg00LowCv_p267_3)
    (forall_fin4 (AllP.mem (AllP.cons lg00LowPg_p267_0_0 (AllP.cons lg00LowPg_p267_0_1 AllP.nil)))
      (AllP.mem (AllP.cons lg00LowPg_p267_1_0 AllP.nil)) (AllP.mem (AllP.cons lg00LowPg_p267_2_0
      AllP.nil)) (AllP.mem (AllP.cons lg00LowPg_p267_3_0 AllP.nil)))
    (forall_fin4 lg00LowPrt_p267_0 lg00LowPrt_p267_1 lg00LowPrt_p267_2 lg00LowPrt_p267_3)
    lg00LowSv_267

theorem lg00LowCv_p268_0 :
    coverOk lg00Cert.cfgLow [0, 1506] 0 [[0], [1]] = true := by
  decide +kernel

end KAM.LG00Cert
