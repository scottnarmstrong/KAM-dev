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
public import KAM.LG00Cert.Low.D5
public import KAM.LG00Cert.Low.T310
public import KAM.LG00Cert.Low.T311
public import KAM.LG00Cert.Low.T312
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Low stage, module 313 (generated)

Pieces: Sv167 (decide), S167 (segment), S168 (segment), Cvp169_0 (decide).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00LowSv_167 :
    partsSegOk lg00CkptLow lg00Jet.prog.ops lg00Cert.weight lg00Cert.cfgLow 167 831 842
      ![(chunksPart lg00Cert.weight 128 55 [lg00LowCh_p167_0_0, lg00LowCh_p167_0_1,
      lg00LowCh_p167_0_2]), ([], 0), ([], 0), ([], 0)] = true := by
  decide +kernel

theorem lg00SegLow_167 :
    lg00CkptLow.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00Cert.cfgLow
      lg00Cert.piEnc 167 = true :=
  segOk_of_partsSegOk (C := lg00CkptLow) (n := 2) (ops := lg00Jet.prog.ops)
    (K := lg00Cert.emb) (wit := lg00Cert.wit) (W := lg00Cert.weight)
    (cfg := lg00Cert.cfgLow) (pe := lg00Cert.piEnc) (j := 167)
    (a := 831) (b := 842) (len := 849)
    (G := ![[[0], [1]], [[0]], [[0]], [[0]]])
    (R := ![(chunksPart lg00Cert.weight 128 55 [lg00LowCh_p167_0_0, lg00LowCh_p167_0_1,
      lg00LowCh_p167_0_2]), ([], 0), ([], 0), ([], 0)])
    (by decide +kernel)
    (forall_fin4 lg00LowCv_p167_0 lg00LowCv_p167_1 lg00LowCv_p167_2 lg00LowCv_p167_3)
    (forall_fin4 (AllP.mem (AllP.cons lg00LowPg_p167_0_0 (AllP.cons lg00LowPg_p167_0_1 AllP.nil)))
      (AllP.mem (AllP.cons lg00LowPg_p167_1_0 AllP.nil)) (AllP.mem (AllP.cons lg00LowPg_p167_2_0
      AllP.nil)) (AllP.mem (AllP.cons lg00LowPg_p167_3_0 AllP.nil)))
    (forall_fin4 lg00LowPrt_p167_0 lg00LowPrt_p167_1 lg00LowPrt_p167_2 lg00LowPrt_p167_3)
    lg00LowSv_167

theorem lg00SegLow_168 :
    lg00CkptLow.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00Cert.cfgLow
      lg00Cert.piEnc 168 = true := by
  rw [segOk_eq_fast]
  decide +kernel

theorem lg00LowCv_p169_0 :
    coverOk lg00Cert.cfgLow [0, 851] 0 [[0], [1], [2]] = true := by
  decide +kernel

end KAM.LG00Cert
