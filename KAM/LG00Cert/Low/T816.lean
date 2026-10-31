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
public import KAM.LG00Cert.Low.D12
public import KAM.LG00Cert.Low.T811
public import KAM.LG00Cert.Low.T812
public import KAM.LG00Cert.Low.T813
public import KAM.LG00Cert.Low.T814
public import KAM.LG00Cert.Low.T815
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Low stage, module 816 (generated)

Pieces: Sv468 (decide), S468 (segment), Cvp469_0 (decide).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00LowSv_468 :
    partsSegOk lg00CkptLow lg00Jet.prog.ops lg00Cert.weight lg00Cert.cfgLow 468 2746 2746
      ![(chunksPart lg00Cert.weight 128 84 [lg00LowCh_p468_0_0, lg00LowCh_p468_0_1,
      lg00LowCh_p468_0_2, lg00LowCh_p468_0_3, lg00LowCh_p468_0_4]), ([], 0), ([], 0), ([], 0)] =
      true := by
  decide +kernel

theorem lg00SegLow_468 :
    lg00CkptLow.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00Cert.cfgLow
      lg00Cert.piEnc 468 = true :=
  segOk_of_partsSegOk (C := lg00CkptLow) (n := 2) (ops := lg00Jet.prog.ops)
    (K := lg00Cert.emb) (wit := lg00Cert.wit) (W := lg00Cert.weight)
    (cfg := lg00Cert.cfgLow) (pe := lg00Cert.piEnc) (j := 468)
    (a := 2746) (b := 2746) (len := 2747)
    (G := ![[[0], [1], [2]], [[0]], [[0]], [[0]]])
    (R := ![(chunksPart lg00Cert.weight 128 84 [lg00LowCh_p468_0_0, lg00LowCh_p468_0_1,
      lg00LowCh_p468_0_2, lg00LowCh_p468_0_3, lg00LowCh_p468_0_4]), ([], 0), ([], 0), ([], 0)])
    (by decide +kernel)
    (forall_fin4 lg00LowCv_p468_0 lg00LowCv_p468_1 lg00LowCv_p468_2 lg00LowCv_p468_3)
    (forall_fin4 (AllP.mem (AllP.cons lg00LowPg_p468_0_0 (AllP.cons lg00LowPg_p468_0_1 (AllP.cons
      lg00LowPg_p468_0_2 AllP.nil)))) (AllP.mem (AllP.cons lg00LowPg_p468_1_0 AllP.nil)) (AllP.mem
      (AllP.cons lg00LowPg_p468_2_0 AllP.nil)) (AllP.mem (AllP.cons lg00LowPg_p468_3_0 AllP.nil)))
    (forall_fin4 lg00LowPrt_p468_0 lg00LowPrt_p468_1 lg00LowPrt_p468_2 lg00LowPrt_p468_3)
    lg00LowSv_468

theorem lg00LowCv_p469_0 :
    coverOk lg00Cert.cfgLow [0, 2748] 0 [[0], [1]] = true := by
  decide +kernel

end KAM.LG00Cert
