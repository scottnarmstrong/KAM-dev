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
public import KAM.LG00Cert.Low.D11
public import KAM.LG00Cert.Low.T743
public import KAM.LG00Cert.Low.T744
public import KAM.LG00Cert.Low.T745
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Low stage, module 746 (generated)

Pieces: Sv432 (decide), S432 (segment), Cvp433_0 (decide).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00LowSv_432 :
    partsSegOk lg00CkptLow lg00Jet.prog.ops lg00Cert.weight lg00Cert.cfgLow 432 2578 2574
      ![(chunksPart lg00Cert.weight 128 54 [lg00LowCh_p432_0_0, lg00LowCh_p432_0_1]), ([], 0), ([],
      0), ([], 0)] = true := by
  decide +kernel

theorem lg00SegLow_432 :
    lg00CkptLow.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00Cert.cfgLow
      lg00Cert.piEnc 432 = true :=
  segOk_of_partsSegOk (C := lg00CkptLow) (n := 2) (ops := lg00Jet.prog.ops)
    (K := lg00Cert.emb) (wit := lg00Cert.wit) (W := lg00Cert.weight)
    (cfg := lg00Cert.cfgLow) (pe := lg00Cert.piEnc) (j := 432)
    (a := 2578) (b := 2574) (len := 2585)
    (G := ![[[0], [1]], [[0]], [[0]], [[0]]])
    (R := ![(chunksPart lg00Cert.weight 128 54 [lg00LowCh_p432_0_0, lg00LowCh_p432_0_1]), ([], 0),
      ([], 0), ([], 0)])
    (by decide +kernel)
    (forall_fin4 lg00LowCv_p432_0 lg00LowCv_p432_1 lg00LowCv_p432_2 lg00LowCv_p432_3)
    (forall_fin4 (AllP.mem (AllP.cons lg00LowPg_p432_0_0 (AllP.cons lg00LowPg_p432_0_1 AllP.nil)))
      (AllP.mem (AllP.cons lg00LowPg_p432_1_0 AllP.nil)) (AllP.mem (AllP.cons lg00LowPg_p432_2_0
      AllP.nil)) (AllP.mem (AllP.cons lg00LowPg_p432_3_0 AllP.nil)))
    (forall_fin4 lg00LowPrt_p432_0 lg00LowPrt_p432_1 lg00LowPrt_p432_2 lg00LowPrt_p432_3)
    lg00LowSv_432

theorem lg00LowCv_p433_0 :
    coverOk lg00Cert.cfgLow [0, 2586] 0 [[0], [1], [2]] = true := by
  decide +kernel

end KAM.LG00Cert
