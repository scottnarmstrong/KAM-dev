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
public import KAM.LG00Cert.Low.D1
public import KAM.LG00Cert.Low.T53
public import KAM.LG00Cert.Low.T54
public import KAM.LG00Cert.Low.T55
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Low stage, module 56 (generated)

Pieces: Sv33 (decide), S33 (segment), Cvp34_0 (decide).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00LowSv_33 :
    partsSegOk lg00CkptLow lg00Jet.prog.ops lg00Cert.weight lg00Cert.cfgLow 33 66 142 ![([], 0),
      ([], 0), (chunksPart lg00Cert.weight 128 60 [lg00LowCh_p33_2_0, lg00LowCh_p33_2_1,
      lg00LowCh_p33_2_2]), ([], 0)] = true := by
  decide +kernel

theorem lg00SegLow_33 :
    lg00CkptLow.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00Cert.cfgLow
      lg00Cert.piEnc 33 = true :=
  segOk_of_partsSegOk (C := lg00CkptLow) (n := 2) (ops := lg00Jet.prog.ops)
    (K := lg00Cert.emb) (wit := lg00Cert.wit) (W := lg00Cert.weight)
    (cfg := lg00Cert.cfgLow) (pe := lg00Cert.piEnc) (j := 33)
    (a := 66) (b := 142) (len := 146)
    (G := ![[[0]], [[0]], [[0], [1]], [[0]]])
    (R := ![([], 0), ([], 0), (chunksPart lg00Cert.weight 128 60 [lg00LowCh_p33_2_0,
      lg00LowCh_p33_2_1, lg00LowCh_p33_2_2]), ([], 0)])
    (by decide +kernel)
    (forall_fin4 lg00LowCv_p33_0 lg00LowCv_p33_1 lg00LowCv_p33_2 lg00LowCv_p33_3)
    (forall_fin4 (AllP.mem (AllP.cons lg00LowPg_p33_0_0 AllP.nil)) (AllP.mem (AllP.cons
      lg00LowPg_p33_1_0 AllP.nil)) (AllP.mem (AllP.cons lg00LowPg_p33_2_0 (AllP.cons
      lg00LowPg_p33_2_1 AllP.nil))) (AllP.mem (AllP.cons lg00LowPg_p33_3_0 AllP.nil)))
    (forall_fin4 lg00LowPrt_p33_0 lg00LowPrt_p33_1 lg00LowPrt_p33_2 lg00LowPrt_p33_3)
    lg00LowSv_33

theorem lg00LowCv_p34_0 :
    coverOk lg00Cert.cfgLow [0, 147] 0 [[0], [1], [2]] = true := by
  decide +kernel

end KAM.LG00Cert
