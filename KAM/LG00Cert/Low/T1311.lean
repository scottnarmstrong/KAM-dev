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
public import KAM.LG00Cert.Low.D19
public import KAM.LG00Cert.Low.T1306
public import KAM.LG00Cert.Low.T1307
public import KAM.LG00Cert.Low.T1308
public import KAM.LG00Cert.Low.T1309
public import KAM.LG00Cert.Low.T1310
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Low stage, module 1311 (generated)

Pieces: Sv797 (decide), S797 (segment).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00LowSv_797 :
    partsSegOk lg00CkptLow lg00Jet.prog.ops lg00Cert.weight lg00Cert.cfgLow 797 4559 5076 ![([],
      0), ([], 0), (chunksPart lg00Cert.weight 128 87 [lg00LowCh_p797_2_0, lg00LowCh_p797_2_1,
      lg00LowCh_p797_2_2, lg00LowCh_p797_2_3, lg00LowCh_p797_2_4, lg00LowCh_p797_2_5]), ([], 0)] =
      true := by
  decide +kernel

theorem lg00SegLow_797 :
    lg00CkptLow.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00Cert.cfgLow
      lg00Cert.piEnc 797 = true :=
  segOk_of_partsSegOk (C := lg00CkptLow) (n := 2) (ops := lg00Jet.prog.ops)
    (K := lg00Cert.emb) (wit := lg00Cert.wit) (W := lg00Cert.weight)
    (cfg := lg00Cert.cfgLow) (pe := lg00Cert.piEnc) (j := 797)
    (a := 4559) (b := 5076) (len := 5091)
    (G := ![[[0]], [[0]], [[0], [1], [2]], [[0]]])
    (R := ![([], 0), ([], 0), (chunksPart lg00Cert.weight 128 87 [lg00LowCh_p797_2_0,
      lg00LowCh_p797_2_1, lg00LowCh_p797_2_2, lg00LowCh_p797_2_3, lg00LowCh_p797_2_4,
      lg00LowCh_p797_2_5]), ([], 0)])
    (by decide +kernel)
    (forall_fin4 lg00LowCv_p797_0 lg00LowCv_p797_1 lg00LowCv_p797_2 lg00LowCv_p797_3)
    (forall_fin4 (AllP.mem (AllP.cons lg00LowPg_p797_0_0 AllP.nil)) (AllP.mem (AllP.cons
      lg00LowPg_p797_1_0 AllP.nil)) (AllP.mem (AllP.cons lg00LowPg_p797_2_0 (AllP.cons
      lg00LowPg_p797_2_1 (AllP.cons lg00LowPg_p797_2_2 AllP.nil)))) (AllP.mem (AllP.cons
      lg00LowPg_p797_3_0 AllP.nil)))
    (forall_fin4 lg00LowPrt_p797_0 lg00LowPrt_p797_1 lg00LowPrt_p797_2 lg00LowPrt_p797_3)
    lg00LowSv_797

end KAM.LG00Cert
