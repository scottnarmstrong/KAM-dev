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
public import KAM.LG00Cert.Low.T664
public import KAM.LG00Cert.Low.T665
public import KAM.LG00Cert.Low.T666
public import KAM.LG00Cert.Low.T667
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Low stage, module 668 (generated)

Pieces: Sv409 (decide), S409 (segment), Cvp410_0 (decide).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00LowSv_409 :
    partsSegOk lg00CkptLow lg00Jet.prog.ops lg00Cert.weight lg00Cert.cfgLow 409 1778 2413
      ![(chunksPart lg00Cert.weight 128 60 [lg00LowCh_p409_0_0, lg00LowCh_p409_0_1,
      lg00LowCh_p409_0_2]), ([], 0), ([], 0), ([], 0)] = true := by
  decide +kernel

theorem lg00SegLow_409 :
    lg00CkptLow.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00Cert.cfgLow
      lg00Cert.piEnc 409 = true :=
  segOk_of_partsSegOk (C := lg00CkptLow) (n := 2) (ops := lg00Jet.prog.ops)
    (K := lg00Cert.emb) (wit := lg00Cert.wit) (W := lg00Cert.weight)
    (cfg := lg00Cert.cfgLow) (pe := lg00Cert.piEnc) (j := 409)
    (a := 1778) (b := 2413) (len := 2431)
    (G := ![[[0], [1]], [[0]], [[0]], [[0]]])
    (R := ![(chunksPart lg00Cert.weight 128 60 [lg00LowCh_p409_0_0, lg00LowCh_p409_0_1,
      lg00LowCh_p409_0_2]), ([], 0), ([], 0), ([], 0)])
    (by decide +kernel)
    (forall_fin4 lg00LowCv_p409_0 lg00LowCv_p409_1 lg00LowCv_p409_2 lg00LowCv_p409_3)
    (forall_fin4 (AllP.mem (AllP.cons lg00LowPg_p409_0_0 (AllP.cons lg00LowPg_p409_0_1 AllP.nil)))
      (AllP.mem (AllP.cons lg00LowPg_p409_1_0 AllP.nil)) (AllP.mem (AllP.cons lg00LowPg_p409_2_0
      AllP.nil)) (AllP.mem (AllP.cons lg00LowPg_p409_3_0 AllP.nil)))
    (forall_fin4 lg00LowPrt_p409_0 lg00LowPrt_p409_1 lg00LowPrt_p409_2 lg00LowPrt_p409_3)
    lg00LowSv_409

theorem lg00LowCv_p410_0 :
    coverOk lg00Cert.cfgLow [0, 2432] 0 [[0], [1]] = true := by
  decide +kernel

end KAM.LG00Cert
