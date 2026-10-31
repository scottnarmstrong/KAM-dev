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
public import KAM.LG00Cert.Low.D10
public import KAM.LG00Cert.Low.T708
public import KAM.LG00Cert.Low.T709
public import KAM.LG00Cert.Low.T710
public import KAM.LG00Cert.Low.T711
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Low stage, module 712 (generated)

Pieces: Sv420 (decide), S420 (segment), Cvp421_0 (decide).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00LowSv_420 :
    partsSegOk lg00CkptLow lg00Jet.prog.ops lg00Cert.weight lg00Cert.cfgLow 420 1778 2415 ![([],
      0), ([], 0), (chunksPart lg00Cert.weight 128 60 [lg00LowCh_p420_2_0, lg00LowCh_p420_2_1,
      lg00LowCh_p420_2_2]), ([], 0)] = true := by
  decide +kernel

theorem lg00SegLow_420 :
    lg00CkptLow.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00Cert.cfgLow
      lg00Cert.piEnc 420 = true :=
  segOk_of_partsSegOk (C := lg00CkptLow) (n := 2) (ops := lg00Jet.prog.ops)
    (K := lg00Cert.emb) (wit := lg00Cert.wit) (W := lg00Cert.weight)
    (cfg := lg00Cert.cfgLow) (pe := lg00Cert.piEnc) (j := 420)
    (a := 1778) (b := 2415) (len := 2442)
    (G := ![[[0]], [[0]], [[0], [1]], [[0]]])
    (R := ![([], 0), ([], 0), (chunksPart lg00Cert.weight 128 60 [lg00LowCh_p420_2_0,
      lg00LowCh_p420_2_1, lg00LowCh_p420_2_2]), ([], 0)])
    (by decide +kernel)
    (forall_fin4 lg00LowCv_p420_0 lg00LowCv_p420_1 lg00LowCv_p420_2 lg00LowCv_p420_3)
    (forall_fin4 (AllP.mem (AllP.cons lg00LowPg_p420_0_0 AllP.nil)) (AllP.mem (AllP.cons
      lg00LowPg_p420_1_0 AllP.nil)) (AllP.mem (AllP.cons lg00LowPg_p420_2_0 (AllP.cons
      lg00LowPg_p420_2_1 AllP.nil))) (AllP.mem (AllP.cons lg00LowPg_p420_3_0 AllP.nil)))
    (forall_fin4 lg00LowPrt_p420_0 lg00LowPrt_p420_1 lg00LowPrt_p420_2 lg00LowPrt_p420_3)
    lg00LowSv_420

theorem lg00LowCv_p421_0 :
    coverOk lg00Cert.cfgLow [0, 2443] 0 [[0], [1], [2]] = true := by
  decide +kernel

end KAM.LG00Cert
