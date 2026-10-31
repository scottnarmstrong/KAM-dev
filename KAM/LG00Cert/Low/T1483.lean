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
public import KAM.LG00Cert.Low.D21
public import KAM.LG00Cert.Low.T1479
public import KAM.LG00Cert.Low.T1480
public import KAM.LG00Cert.Low.T1481
public import KAM.LG00Cert.Low.T1482
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Low stage, module 1483 (generated)

Pieces: Sv949 (decide), S949 (segment), Cvp950_0 (decide), Gp950_0_0 (group).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00LowSv_949 :
    partsSegOk lg00CkptLow lg00Jet.prog.ops lg00Cert.weight lg00Cert.cfgLow 949 5150 6213
      ![(chunksPart lg00Cert.weight 128 64 [lg00LowCh_p949_0_0, lg00LowCh_p949_0_1,
      lg00LowCh_p949_0_2]), ([], 0), ([], 0), ([], 0)] = true := by
  decide +kernel

theorem lg00SegLow_949 :
    lg00CkptLow.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00Cert.cfgLow
      lg00Cert.piEnc 949 = true :=
  segOk_of_partsSegOk (C := lg00CkptLow) (n := 2) (ops := lg00Jet.prog.ops)
    (K := lg00Cert.emb) (wit := lg00Cert.wit) (W := lg00Cert.weight)
    (cfg := lg00Cert.cfgLow) (pe := lg00Cert.piEnc) (j := 949)
    (a := 5150) (b := 6213) (len := 6228)
    (G := ![[[0], [1]], [[0]], [[0]], [[0]]])
    (R := ![(chunksPart lg00Cert.weight 128 64 [lg00LowCh_p949_0_0, lg00LowCh_p949_0_1,
      lg00LowCh_p949_0_2]), ([], 0), ([], 0), ([], 0)])
    (by decide +kernel)
    (forall_fin4 lg00LowCv_p949_0 lg00LowCv_p949_1 lg00LowCv_p949_2 lg00LowCv_p949_3)
    (forall_fin4 (AllP.mem (AllP.cons lg00LowPg_p949_0_0 (AllP.cons lg00LowPg_p949_0_1 AllP.nil)))
      (AllP.mem (AllP.cons lg00LowPg_p949_1_0 AllP.nil)) (AllP.mem (AllP.cons lg00LowPg_p949_2_0
      AllP.nil)) (AllP.mem (AllP.cons lg00LowPg_p949_3_0 AllP.nil)))
    (forall_fin4 lg00LowPrt_p949_0 lg00LowPrt_p949_1 lg00LowPrt_p949_2 lg00LowPrt_p949_3)
    lg00LowSv_949

theorem lg00LowCv_p950_0 :
    coverOk lg00Cert.cfgLow [0, 6229] 0 [[0]] = true := by
  decide +kernel

theorem lg00LowPg_p950_0_0 :
    groupOk lg00Cert.cfgLow [0, 6229]
      ((lg00CkptLow.slotPair lg00Cert.weight 5150).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 6214).1.poly)
      0 [0] = true := by
  decide +kernel

end KAM.LG00Cert
