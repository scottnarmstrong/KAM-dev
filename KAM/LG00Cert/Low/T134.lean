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
public import KAM.LG00Cert.Low.D2
public import KAM.LG00Cert.Low.T130
public import KAM.LG00Cert.Low.T131
public import KAM.LG00Cert.Low.T132
public import KAM.LG00Cert.Low.T133
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Low stage, module 134 (generated)

Pieces: Sv73 (decide), S73 (segment), Cvp74_0 (decide), Gp74_0_0 (group).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00LowSv_73 :
    partsSegOk lg00CkptLow lg00Jet.prog.ops lg00Cert.weight lg00Cert.cfgLow 73 189 306 ![([], 0),
      ([], 0), (chunksPart lg00Cert.weight 128 61 [lg00LowCh_p73_2_0, lg00LowCh_p73_2_1,
      lg00LowCh_p73_2_2]), ([], 0)] = true := by
  decide +kernel

theorem lg00SegLow_73 :
    lg00CkptLow.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00Cert.cfgLow
      lg00Cert.piEnc 73 = true :=
  segOk_of_partsSegOk (C := lg00CkptLow) (n := 2) (ops := lg00Jet.prog.ops)
    (K := lg00Cert.emb) (wit := lg00Cert.wit) (W := lg00Cert.weight)
    (cfg := lg00Cert.cfgLow) (pe := lg00Cert.piEnc) (j := 73)
    (a := 189) (b := 306) (len := 313)
    (G := ![[[0]], [[0]], [[0], [1]], [[0]]])
    (R := ![([], 0), ([], 0), (chunksPart lg00Cert.weight 128 61 [lg00LowCh_p73_2_0,
      lg00LowCh_p73_2_1, lg00LowCh_p73_2_2]), ([], 0)])
    (by decide +kernel)
    (forall_fin4 lg00LowCv_p73_0 lg00LowCv_p73_1 lg00LowCv_p73_2 lg00LowCv_p73_3)
    (forall_fin4 (AllP.mem (AllP.cons lg00LowPg_p73_0_0 AllP.nil)) (AllP.mem (AllP.cons
      lg00LowPg_p73_1_0 AllP.nil)) (AllP.mem (AllP.cons lg00LowPg_p73_2_0 (AllP.cons
      lg00LowPg_p73_2_1 AllP.nil))) (AllP.mem (AllP.cons lg00LowPg_p73_3_0 AllP.nil)))
    (forall_fin4 lg00LowPrt_p73_0 lg00LowPrt_p73_1 lg00LowPrt_p73_2 lg00LowPrt_p73_3)
    lg00LowSv_73

theorem lg00LowCv_p74_0 :
    coverOk lg00Cert.cfgLow [0, 314] 0 [[0]] = true := by
  decide +kernel

theorem lg00LowPg_p74_0_0 :
    groupOk lg00Cert.cfgLow [0, 314]
      ((lg00CkptLow.slotPair lg00Cert.weight 189).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 306).1.poly)
      0 [0] = true := by
  decide +kernel

end KAM.LG00Cert
