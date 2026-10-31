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
public import KAM.LG00Cert.Low.T688
public import KAM.LG00Cert.Low.T689
public import KAM.LG00Cert.Low.T690
public import KAM.LG00Cert.Low.T691
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Low stage, module 692 (generated)

Pieces: Sv415 (decide), S415 (segment), Cvp416_0 (decide).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00LowSv_415 :
    partsSegOk lg00CkptLow lg00Jet.prog.ops lg00Cert.weight lg00Cert.cfgLow 415 1777 2418
      ![(chunksPart lg00Cert.weight 128 59 [lg00LowCh_p415_0_0, lg00LowCh_p415_0_1,
      lg00LowCh_p415_0_2]), ([], 0), ([], 0), ([], 0)] = true := by
  decide +kernel

theorem lg00SegLow_415 :
    lg00CkptLow.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00Cert.cfgLow
      lg00Cert.piEnc 415 = true :=
  segOk_of_partsSegOk (C := lg00CkptLow) (n := 2) (ops := lg00Jet.prog.ops)
    (K := lg00Cert.emb) (wit := lg00Cert.wit) (W := lg00Cert.weight)
    (cfg := lg00Cert.cfgLow) (pe := lg00Cert.piEnc) (j := 415)
    (a := 1777) (b := 2418) (len := 2437)
    (G := ![[[0], [1]], [[0]], [[0]], [[0]]])
    (R := ![(chunksPart lg00Cert.weight 128 59 [lg00LowCh_p415_0_0, lg00LowCh_p415_0_1,
      lg00LowCh_p415_0_2]), ([], 0), ([], 0), ([], 0)])
    (by decide +kernel)
    (forall_fin4 lg00LowCv_p415_0 lg00LowCv_p415_1 lg00LowCv_p415_2 lg00LowCv_p415_3)
    (forall_fin4 (AllP.mem (AllP.cons lg00LowPg_p415_0_0 (AllP.cons lg00LowPg_p415_0_1 AllP.nil)))
      (AllP.mem (AllP.cons lg00LowPg_p415_1_0 AllP.nil)) (AllP.mem (AllP.cons lg00LowPg_p415_2_0
      AllP.nil)) (AllP.mem (AllP.cons lg00LowPg_p415_3_0 AllP.nil)))
    (forall_fin4 lg00LowPrt_p415_0 lg00LowPrt_p415_1 lg00LowPrt_p415_2 lg00LowPrt_p415_3)
    lg00LowSv_415

theorem lg00LowCv_p416_0 :
    coverOk lg00Cert.cfgLow [0, 2438] 0 [[0], [1]] = true := by
  decide +kernel

end KAM.LG00Cert
