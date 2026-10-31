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
public import KAM.LG00Cert.Low.T451
public import KAM.LG00Cert.Low.T452
public import KAM.LG00Cert.Low.T453
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Low stage, module 454 (generated)

Pieces: Rp272_3 (part), Sv272 (decide), S272 (segment), Cvp273_0 (decide).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00LowPrt_p272_3 :
    realPart lg00Cert.weight lg00Cert.cfgLow [0, 1510]
      ((lg00CkptLow.slotPair lg00Cert.weight 849).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 1491).1.poly)
      3 = some ([], 0) := by
  decide +kernel

theorem lg00LowSv_272 :
    partsSegOk lg00CkptLow lg00Jet.prog.ops lg00Cert.weight lg00Cert.cfgLow 272 849 1491
      ![(chunksPart lg00Cert.weight 128 57 [lg00LowCh_p272_0_0, lg00LowCh_p272_0_1,
      lg00LowCh_p272_0_2]), ([], 0), ([], 0), ([], 0)] = true := by
  decide +kernel

theorem lg00SegLow_272 :
    lg00CkptLow.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00Cert.cfgLow
      lg00Cert.piEnc 272 = true :=
  segOk_of_partsSegOk (C := lg00CkptLow) (n := 2) (ops := lg00Jet.prog.ops)
    (K := lg00Cert.emb) (wit := lg00Cert.wit) (W := lg00Cert.weight)
    (cfg := lg00Cert.cfgLow) (pe := lg00Cert.piEnc) (j := 272)
    (a := 849) (b := 1491) (len := 1510)
    (G := ![[[0], [1]], [[0]], [[0]], [[0]]])
    (R := ![(chunksPart lg00Cert.weight 128 57 [lg00LowCh_p272_0_0, lg00LowCh_p272_0_1,
      lg00LowCh_p272_0_2]), ([], 0), ([], 0), ([], 0)])
    (by decide +kernel)
    (forall_fin4 lg00LowCv_p272_0 lg00LowCv_p272_1 lg00LowCv_p272_2 lg00LowCv_p272_3)
    (forall_fin4 (AllP.mem (AllP.cons lg00LowPg_p272_0_0 (AllP.cons lg00LowPg_p272_0_1 AllP.nil)))
      (AllP.mem (AllP.cons lg00LowPg_p272_1_0 AllP.nil)) (AllP.mem (AllP.cons lg00LowPg_p272_2_0
      AllP.nil)) (AllP.mem (AllP.cons lg00LowPg_p272_3_0 AllP.nil)))
    (forall_fin4 lg00LowPrt_p272_0 lg00LowPrt_p272_1 lg00LowPrt_p272_2 lg00LowPrt_p272_3)
    lg00LowSv_272

theorem lg00LowCv_p273_0 :
    coverOk lg00Cert.cfgLow [0, 1511] 0 [[0]] = true := by
  decide +kernel

end KAM.LG00Cert
