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
public import KAM.LG00Cert.Low.D6
public import KAM.LG00Cert.Low.T422
public import KAM.LG00Cert.Low.T423
public import KAM.LG00Cert.Low.T424
public import KAM.LG00Cert.Low.T425
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Low stage, module 426 (generated)

Pieces: Sv264 (decide), S264 (segment), Cvp265_0 (decide).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00LowSv_264 :
    partsSegOk lg00CkptLow lg00Jet.prog.ops lg00Cert.weight lg00Cert.cfgLow 264 849 1487 ![([], 0),
      ([], 0), (chunksPart lg00Cert.weight 128 57 [lg00LowCh_p264_2_0, lg00LowCh_p264_2_1,
      lg00LowCh_p264_2_2]), ([], 0)] = true := by
  decide +kernel

theorem lg00SegLow_264 :
    lg00CkptLow.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00Cert.cfgLow
      lg00Cert.piEnc 264 = true :=
  segOk_of_partsSegOk (C := lg00CkptLow) (n := 2) (ops := lg00Jet.prog.ops)
    (K := lg00Cert.emb) (wit := lg00Cert.wit) (W := lg00Cert.weight)
    (cfg := lg00Cert.cfgLow) (pe := lg00Cert.piEnc) (j := 264)
    (a := 849) (b := 1487) (len := 1502)
    (G := ![[[0]], [[0]], [[0], [1]], [[0]]])
    (R := ![([], 0), ([], 0), (chunksPart lg00Cert.weight 128 57 [lg00LowCh_p264_2_0,
      lg00LowCh_p264_2_1, lg00LowCh_p264_2_2]), ([], 0)])
    (by decide +kernel)
    (forall_fin4 lg00LowCv_p264_0 lg00LowCv_p264_1 lg00LowCv_p264_2 lg00LowCv_p264_3)
    (forall_fin4 (AllP.mem (AllP.cons lg00LowPg_p264_0_0 AllP.nil)) (AllP.mem (AllP.cons
      lg00LowPg_p264_1_0 AllP.nil)) (AllP.mem (AllP.cons lg00LowPg_p264_2_0 (AllP.cons
      lg00LowPg_p264_2_1 AllP.nil))) (AllP.mem (AllP.cons lg00LowPg_p264_3_0 AllP.nil)))
    (forall_fin4 lg00LowPrt_p264_0 lg00LowPrt_p264_1 lg00LowPrt_p264_2 lg00LowPrt_p264_3)
    lg00LowSv_264

theorem lg00LowCv_p265_0 :
    coverOk lg00Cert.cfgLow [0, 1503] 0 [[0], [1]] = true := by
  decide +kernel

end KAM.LG00Cert
