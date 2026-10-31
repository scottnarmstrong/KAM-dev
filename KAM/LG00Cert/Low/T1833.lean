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
public import KAM.LG00Cert.Low.D27
public import KAM.LG00Cert.Low.T1829
public import KAM.LG00Cert.Low.T1830
public import KAM.LG00Cert.Low.T1831
public import KAM.LG00Cert.Low.T1832
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Low stage, module 1833 (generated)

Pieces: Sv1129 (decide), S1129 (segment), S1130 (segment), Cvp1131_0 (decide).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00LowSv_1129 :
    partsSegOk lg00CkptLow lg00Jet.prog.ops lg00Cert.weight lg00Cert.cfgLow 1129 2807 7170
      ![(chunksPart lg00Cert.weight 128 78 [lg00LowCh_p1129_0_0, lg00LowCh_p1129_0_1,
      lg00LowCh_p1129_0_2, lg00LowCh_p1129_0_3, lg00LowCh_p1129_0_4]), ([], 0), ([], 0), ([], 0)] =
      true := by
  decide +kernel

theorem lg00SegLow_1129 :
    lg00CkptLow.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00Cert.cfgLow
      lg00Cert.piEnc 1129 = true :=
  segOk_of_partsSegOk (C := lg00CkptLow) (n := 2) (ops := lg00Jet.prog.ops)
    (K := lg00Cert.emb) (wit := lg00Cert.wit) (W := lg00Cert.weight)
    (cfg := lg00Cert.cfgLow) (pe := lg00Cert.piEnc) (j := 1129)
    (a := 2807) (b := 7170) (len := 7264)
    (G := ![[[0], [1]], [[0]], [[0]], [[0]]])
    (R := ![(chunksPart lg00Cert.weight 128 78 [lg00LowCh_p1129_0_0, lg00LowCh_p1129_0_1,
      lg00LowCh_p1129_0_2, lg00LowCh_p1129_0_3, lg00LowCh_p1129_0_4]), ([], 0), ([], 0), ([], 0)])
    (by decide +kernel)
    (forall_fin4 lg00LowCv_p1129_0 lg00LowCv_p1129_1 lg00LowCv_p1129_2 lg00LowCv_p1129_3)
    (forall_fin4 (AllP.mem (AllP.cons lg00LowPg_p1129_0_0 (AllP.cons lg00LowPg_p1129_0_1
      AllP.nil))) (AllP.mem (AllP.cons lg00LowPg_p1129_1_0 AllP.nil)) (AllP.mem (AllP.cons
      lg00LowPg_p1129_2_0 AllP.nil)) (AllP.mem (AllP.cons lg00LowPg_p1129_3_0 AllP.nil)))
    (forall_fin4 lg00LowPrt_p1129_0 lg00LowPrt_p1129_1 lg00LowPrt_p1129_2 lg00LowPrt_p1129_3)
    lg00LowSv_1129

theorem lg00SegLow_1130 :
    lg00CkptLow.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00Cert.cfgLow
      lg00Cert.piEnc 1130 = true := by
  rw [segOk_eq_fast]
  decide +kernel

theorem lg00LowCv_p1131_0 :
    coverOk lg00Cert.cfgLow [0, 7267] 0 [[0], [1]] = true := by
  decide +kernel

end KAM.LG00Cert
