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
public import KAM.LG00Cert.Low.D29
public import KAM.LG00Cert.Low.T1885
public import KAM.LG00Cert.Low.T1886
public import KAM.LG00Cert.Low.T1887
public import KAM.LG00Cert.Low.T1888
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Low stage, module 1889 (generated)

Pieces: Sv1150 (decide), S1150 (segment), S1151 (segment), Cvp1152_0 (decide).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00LowSv_1150 :
    partsSegOk lg00CkptLow lg00Jet.prog.ops lg00Cert.weight lg00Cert.cfgLow 1150 2809 6295
      ![(chunksPart lg00Cert.weight 128 79 [lg00LowCh_p1150_0_0, lg00LowCh_p1150_0_1,
      lg00LowCh_p1150_0_2, lg00LowCh_p1150_0_3, lg00LowCh_p1150_0_4]), ([], 0), ([], 0), ([], 0)] =
      true := by
  decide +kernel

theorem lg00SegLow_1150 :
    lg00CkptLow.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00Cert.cfgLow
      lg00Cert.piEnc 1150 = true :=
  segOk_of_partsSegOk (C := lg00CkptLow) (n := 2) (ops := lg00Jet.prog.ops)
    (K := lg00Cert.emb) (wit := lg00Cert.wit) (W := lg00Cert.weight)
    (cfg := lg00Cert.cfgLow) (pe := lg00Cert.piEnc) (j := 1150)
    (a := 2809) (b := 6295) (len := 7288)
    (G := ![[[0], [1]], [[0]], [[0]], [[0]]])
    (R := ![(chunksPart lg00Cert.weight 128 79 [lg00LowCh_p1150_0_0, lg00LowCh_p1150_0_1,
      lg00LowCh_p1150_0_2, lg00LowCh_p1150_0_3, lg00LowCh_p1150_0_4]), ([], 0), ([], 0), ([], 0)])
    (by decide +kernel)
    (forall_fin4 lg00LowCv_p1150_0 lg00LowCv_p1150_1 lg00LowCv_p1150_2 lg00LowCv_p1150_3)
    (forall_fin4 (AllP.mem (AllP.cons lg00LowPg_p1150_0_0 (AllP.cons lg00LowPg_p1150_0_1
      AllP.nil))) (AllP.mem (AllP.cons lg00LowPg_p1150_1_0 AllP.nil)) (AllP.mem (AllP.cons
      lg00LowPg_p1150_2_0 AllP.nil)) (AllP.mem (AllP.cons lg00LowPg_p1150_3_0 AllP.nil)))
    (forall_fin4 lg00LowPrt_p1150_0 lg00LowPrt_p1150_1 lg00LowPrt_p1150_2 lg00LowPrt_p1150_3)
    lg00LowSv_1150

theorem lg00SegLow_1151 :
    lg00CkptLow.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00Cert.cfgLow
      lg00Cert.piEnc 1151 = true := by
  rw [segOk_eq_fast]
  decide +kernel

theorem lg00LowCv_p1152_0 :
    coverOk lg00Cert.cfgLow [0, 7290] 0 [[0], [1]] = true := by
  decide +kernel

end KAM.LG00Cert
