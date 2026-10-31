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
public import KAM.LG00Cert.Low.D17
public import KAM.LG00Cert.Low.T1171
public import KAM.LG00Cert.Low.T1172
public import KAM.LG00Cert.Low.T1173
public import KAM.LG00Cert.Low.T1174
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Low stage, module 1175 (generated)

Pieces: Sv712 (decide), S712 (segment), Cvp713_0 (decide).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00LowSv_712 :
    partsSegOk lg00CkptLow lg00Jet.prog.ops lg00Cert.weight lg00Cert.cfgLow 712 3674 4469 ![([],
      0), ([], 0), (chunksPart lg00Cert.weight 128 63 [lg00LowCh_p712_2_0, lg00LowCh_p712_2_1,
      lg00LowCh_p712_2_2]), ([], 0)] = true := by
  decide +kernel

theorem lg00SegLow_712 :
    lg00CkptLow.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00Cert.cfgLow
      lg00Cert.piEnc 712 = true :=
  segOk_of_partsSegOk (C := lg00CkptLow) (n := 2) (ops := lg00Jet.prog.ops)
    (K := lg00Cert.emb) (wit := lg00Cert.wit) (W := lg00Cert.weight)
    (cfg := lg00Cert.cfgLow) (pe := lg00Cert.piEnc) (j := 712)
    (a := 3674) (b := 4469) (len := 4484)
    (G := ![[[0]], [[0]], [[0], [1]], [[0]]])
    (R := ![([], 0), ([], 0), (chunksPart lg00Cert.weight 128 63 [lg00LowCh_p712_2_0,
      lg00LowCh_p712_2_1, lg00LowCh_p712_2_2]), ([], 0)])
    (by decide +kernel)
    (forall_fin4 lg00LowCv_p712_0 lg00LowCv_p712_1 lg00LowCv_p712_2 lg00LowCv_p712_3)
    (forall_fin4 (AllP.mem (AllP.cons lg00LowPg_p712_0_0 AllP.nil)) (AllP.mem (AllP.cons
      lg00LowPg_p712_1_0 AllP.nil)) (AllP.mem (AllP.cons lg00LowPg_p712_2_0 (AllP.cons
      lg00LowPg_p712_2_1 AllP.nil))) (AllP.mem (AllP.cons lg00LowPg_p712_3_0 AllP.nil)))
    (forall_fin4 lg00LowPrt_p712_0 lg00LowPrt_p712_1 lg00LowPrt_p712_2 lg00LowPrt_p712_3)
    lg00LowSv_712

theorem lg00LowCv_p713_0 :
    coverOk lg00Cert.cfgLow [0, 4485] 0 [[0], [1], [2]] = true := by
  decide +kernel

end KAM.LG00Cert
