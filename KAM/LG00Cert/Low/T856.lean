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
public import KAM.LG00Cert.Low.T851
public import KAM.LG00Cert.Low.T852
public import KAM.LG00Cert.Low.T853
public import KAM.LG00Cert.Low.T854
public import KAM.LG00Cert.Low.T855
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Low stage, module 856 (generated)

Pieces: Sv480 (decide), S480 (segment), Cvp481_0 (decide).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00LowSv_480 :
    partsSegOk lg00CkptLow lg00Jet.prog.ops lg00Cert.weight lg00Cert.cfgLow 480 2745 2779
      ![(chunksPart lg00Cert.weight 128 83 [lg00LowCh_p480_0_0, lg00LowCh_p480_0_1,
      lg00LowCh_p480_0_2, lg00LowCh_p480_0_3, lg00LowCh_p480_0_4]), ([], 0), ([], 0), ([], 0)] =
      true := by
  decide +kernel

theorem lg00SegLow_480 :
    lg00CkptLow.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00Cert.cfgLow
      lg00Cert.piEnc 480 = true :=
  segOk_of_partsSegOk (C := lg00CkptLow) (n := 2) (ops := lg00Jet.prog.ops)
    (K := lg00Cert.emb) (wit := lg00Cert.wit) (W := lg00Cert.weight)
    (cfg := lg00Cert.cfgLow) (pe := lg00Cert.piEnc) (j := 480)
    (a := 2745) (b := 2779) (len := 2794)
    (G := ![[[0], [1], [2]], [[0]], [[0]], [[0]]])
    (R := ![(chunksPart lg00Cert.weight 128 83 [lg00LowCh_p480_0_0, lg00LowCh_p480_0_1,
      lg00LowCh_p480_0_2, lg00LowCh_p480_0_3, lg00LowCh_p480_0_4]), ([], 0), ([], 0), ([], 0)])
    (by decide +kernel)
    (forall_fin4 lg00LowCv_p480_0 lg00LowCv_p480_1 lg00LowCv_p480_2 lg00LowCv_p480_3)
    (forall_fin4 (AllP.mem (AllP.cons lg00LowPg_p480_0_0 (AllP.cons lg00LowPg_p480_0_1 (AllP.cons
      lg00LowPg_p480_0_2 AllP.nil)))) (AllP.mem (AllP.cons lg00LowPg_p480_1_0 AllP.nil)) (AllP.mem
      (AllP.cons lg00LowPg_p480_2_0 AllP.nil)) (AllP.mem (AllP.cons lg00LowPg_p480_3_0 AllP.nil)))
    (forall_fin4 lg00LowPrt_p480_0 lg00LowPrt_p480_1 lg00LowPrt_p480_2 lg00LowPrt_p480_3)
    lg00LowSv_480

theorem lg00LowCv_p481_0 :
    coverOk lg00Cert.cfgLow [0, 2795] 0 [[0], [1]] = true := by
  decide +kernel

end KAM.LG00Cert
