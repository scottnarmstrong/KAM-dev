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
public import KAM.LG00Cert.Low.D25
public import KAM.LG00Cert.Low.T1737
public import KAM.LG00Cert.Low.T1738
public import KAM.LG00Cert.Low.T1739
public import KAM.LG00Cert.Low.T1740
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Low stage, module 1741 (generated)

Pieces: Sv1097 (decide), S1097 (segment), Cvp1098_0 (decide).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00LowSv_1097 :
    partsSegOk lg00CkptLow lg00Jet.prog.ops lg00Cert.weight lg00Cert.cfgLow 1097 2808 7197
      ![(chunksPart lg00Cert.weight 128 74 [lg00LowCh_p1097_0_0, lg00LowCh_p1097_0_1,
      lg00LowCh_p1097_0_2, lg00LowCh_p1097_0_3]), ([], 0), ([], 0), ([], 0)] = true := by
  decide +kernel

theorem lg00SegLow_1097 :
    lg00CkptLow.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00Cert.cfgLow
      lg00Cert.piEnc 1097 = true :=
  segOk_of_partsSegOk (C := lg00CkptLow) (n := 2) (ops := lg00Jet.prog.ops)
    (K := lg00Cert.emb) (wit := lg00Cert.wit) (W := lg00Cert.weight)
    (cfg := lg00Cert.cfgLow) (pe := lg00Cert.piEnc) (j := 1097)
    (a := 2808) (b := 7197) (len := 7232)
    (G := ![[[0], [1]], [[0]], [[0]], [[0]]])
    (R := ![(chunksPart lg00Cert.weight 128 74 [lg00LowCh_p1097_0_0, lg00LowCh_p1097_0_1,
      lg00LowCh_p1097_0_2, lg00LowCh_p1097_0_3]), ([], 0), ([], 0), ([], 0)])
    (by decide +kernel)
    (forall_fin4 lg00LowCv_p1097_0 lg00LowCv_p1097_1 lg00LowCv_p1097_2 lg00LowCv_p1097_3)
    (forall_fin4 (AllP.mem (AllP.cons lg00LowPg_p1097_0_0 (AllP.cons lg00LowPg_p1097_0_1
      AllP.nil))) (AllP.mem (AllP.cons lg00LowPg_p1097_1_0 AllP.nil)) (AllP.mem (AllP.cons
      lg00LowPg_p1097_2_0 AllP.nil)) (AllP.mem (AllP.cons lg00LowPg_p1097_3_0 AllP.nil)))
    (forall_fin4 lg00LowPrt_p1097_0 lg00LowPrt_p1097_1 lg00LowPrt_p1097_2 lg00LowPrt_p1097_3)
    lg00LowSv_1097

theorem lg00LowCv_p1098_0 :
    coverOk lg00Cert.cfgLow [0, 7233] 0 [[0], [1]] = true := by
  decide +kernel

end KAM.LG00Cert
