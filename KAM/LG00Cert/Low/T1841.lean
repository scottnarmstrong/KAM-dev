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
public import KAM.LG00Cert.Low.T1837
public import KAM.LG00Cert.Low.T1838
public import KAM.LG00Cert.Low.T1839
public import KAM.LG00Cert.Low.T1840
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Low stage, module 1841 (generated)

Pieces: Sv1132 (decide), S1132 (segment), S1133 (segment), Cvp1134_0 (decide).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00LowSv_1132 :
    partsSegOk lg00CkptLow lg00Jet.prog.ops lg00Cert.weight lg00Cert.cfgLow 1132 2809 7200
      ![(chunksPart lg00Cert.weight 128 81 [lg00LowCh_p1132_0_0, lg00LowCh_p1132_0_1,
      lg00LowCh_p1132_0_2, lg00LowCh_p1132_0_3, lg00LowCh_p1132_0_4]), ([], 0), ([], 0), ([], 0)] =
      true := by
  decide +kernel

theorem lg00SegLow_1132 :
    lg00CkptLow.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00Cert.cfgLow
      lg00Cert.piEnc 1132 = true :=
  segOk_of_partsSegOk (C := lg00CkptLow) (n := 2) (ops := lg00Jet.prog.ops)
    (K := lg00Cert.emb) (wit := lg00Cert.wit) (W := lg00Cert.weight)
    (cfg := lg00Cert.cfgLow) (pe := lg00Cert.piEnc) (j := 1132)
    (a := 2809) (b := 7200) (len := 7268)
    (G := ![[[0], [1]], [[0]], [[0]], [[0]]])
    (R := ![(chunksPart lg00Cert.weight 128 81 [lg00LowCh_p1132_0_0, lg00LowCh_p1132_0_1,
      lg00LowCh_p1132_0_2, lg00LowCh_p1132_0_3, lg00LowCh_p1132_0_4]), ([], 0), ([], 0), ([], 0)])
    (by decide +kernel)
    (forall_fin4 lg00LowCv_p1132_0 lg00LowCv_p1132_1 lg00LowCv_p1132_2 lg00LowCv_p1132_3)
    (forall_fin4 (AllP.mem (AllP.cons lg00LowPg_p1132_0_0 (AllP.cons lg00LowPg_p1132_0_1
      AllP.nil))) (AllP.mem (AllP.cons lg00LowPg_p1132_1_0 AllP.nil)) (AllP.mem (AllP.cons
      lg00LowPg_p1132_2_0 AllP.nil)) (AllP.mem (AllP.cons lg00LowPg_p1132_3_0 AllP.nil)))
    (forall_fin4 lg00LowPrt_p1132_0 lg00LowPrt_p1132_1 lg00LowPrt_p1132_2 lg00LowPrt_p1132_3)
    lg00LowSv_1132

theorem lg00SegLow_1133 :
    lg00CkptLow.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00Cert.cfgLow
      lg00Cert.piEnc 1133 = true := by
  rw [segOk_eq_fast]
  decide +kernel

theorem lg00LowCv_p1134_0 :
    coverOk lg00Cert.cfgLow [0, 7270] 0 [[0], [1]] = true := by
  decide +kernel

end KAM.LG00Cert
