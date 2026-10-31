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
public import KAM.LG00Cert.Low.D14
public import KAM.LG00Cert.Low.T860
public import KAM.LG00Cert.Low.T861
public import KAM.LG00Cert.Low.T862
public import KAM.LG00Cert.Low.T863
public import KAM.LG00Cert.Low.T864
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Low stage, module 865 (generated)

Pieces: Sv482 (decide), S482 (segment), Cvp483_0 (decide).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00LowSv_482 :
    partsSegOk lg00CkptLow lg00Jet.prog.ops lg00Cert.weight lg00Cert.cfgLow 482 2752 2779
      ![(chunksPart lg00Cert.weight 128 82 [lg00LowCh_p482_0_0, lg00LowCh_p482_0_1,
      lg00LowCh_p482_0_2, lg00LowCh_p482_0_3, lg00LowCh_p482_0_4]), ([], 0), ([], 0), ([], 0)] =
      true := by
  decide +kernel

theorem lg00SegLow_482 :
    lg00CkptLow.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00Cert.cfgLow
      lg00Cert.piEnc 482 = true :=
  segOk_of_partsSegOk (C := lg00CkptLow) (n := 2) (ops := lg00Jet.prog.ops)
    (K := lg00Cert.emb) (wit := lg00Cert.wit) (W := lg00Cert.weight)
    (cfg := lg00Cert.cfgLow) (pe := lg00Cert.piEnc) (j := 482)
    (a := 2752) (b := 2779) (len := 2796)
    (G := ![[[0], [1], [2]], [[0]], [[0]], [[0]]])
    (R := ![(chunksPart lg00Cert.weight 128 82 [lg00LowCh_p482_0_0, lg00LowCh_p482_0_1,
      lg00LowCh_p482_0_2, lg00LowCh_p482_0_3, lg00LowCh_p482_0_4]), ([], 0), ([], 0), ([], 0)])
    (by decide +kernel)
    (forall_fin4 lg00LowCv_p482_0 lg00LowCv_p482_1 lg00LowCv_p482_2 lg00LowCv_p482_3)
    (forall_fin4 (AllP.mem (AllP.cons lg00LowPg_p482_0_0 (AllP.cons lg00LowPg_p482_0_1 (AllP.cons
      lg00LowPg_p482_0_2 AllP.nil)))) (AllP.mem (AllP.cons lg00LowPg_p482_1_0 AllP.nil)) (AllP.mem
      (AllP.cons lg00LowPg_p482_2_0 AllP.nil)) (AllP.mem (AllP.cons lg00LowPg_p482_3_0 AllP.nil)))
    (forall_fin4 lg00LowPrt_p482_0 lg00LowPrt_p482_1 lg00LowPrt_p482_2 lg00LowPrt_p482_3)
    lg00LowSv_482

theorem lg00LowCv_p483_0 :
    coverOk lg00Cert.cfgLow [0, 2797] 0 [[0], [1], [2]] = true := by
  decide +kernel

end KAM.LG00Cert
