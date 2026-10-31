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
public import KAM.LG00Cert.Low.D20
public import KAM.LG00Cert.Low.T1333
public import KAM.LG00Cert.Low.T1334
public import KAM.LG00Cert.Low.T1335
public import KAM.LG00Cert.Low.T1336
public import KAM.LG00Cert.Low.T1337
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Low stage, module 1338 (generated)

Pieces: Sv808 (decide), S808 (segment).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00LowSv_808 :
    partsSegOk lg00CkptLow lg00Jet.prog.ops lg00Cert.weight lg00Cert.cfgLow 808 5142 5149
      ![(chunksPart lg00Cert.weight 128 78 [lg00LowCh_p808_0_0, lg00LowCh_p808_0_1,
      lg00LowCh_p808_0_2, lg00LowCh_p808_0_3, lg00LowCh_p808_0_4]), ([], 0), ([], 0), ([], 0)] =
      true := by
  decide +kernel

theorem lg00SegLow_808 :
    lg00CkptLow.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00Cert.cfgLow
      lg00Cert.piEnc 808 = true :=
  segOk_of_partsSegOk (C := lg00CkptLow) (n := 2) (ops := lg00Jet.prog.ops)
    (K := lg00Cert.emb) (wit := lg00Cert.wit) (W := lg00Cert.weight)
    (cfg := lg00Cert.cfgLow) (pe := lg00Cert.piEnc) (j := 808)
    (a := 5142) (b := 5149) (len := 5150)
    (G := ![[[0], [1], [2]], [[0]], [[0]], [[0]]])
    (R := ![(chunksPart lg00Cert.weight 128 78 [lg00LowCh_p808_0_0, lg00LowCh_p808_0_1,
      lg00LowCh_p808_0_2, lg00LowCh_p808_0_3, lg00LowCh_p808_0_4]), ([], 0), ([], 0), ([], 0)])
    (by decide +kernel)
    (forall_fin4 lg00LowCv_p808_0 lg00LowCv_p808_1 lg00LowCv_p808_2 lg00LowCv_p808_3)
    (forall_fin4 (AllP.mem (AllP.cons lg00LowPg_p808_0_0 (AllP.cons lg00LowPg_p808_0_1 (AllP.cons
      lg00LowPg_p808_0_2 AllP.nil)))) (AllP.mem (AllP.cons lg00LowPg_p808_1_0 AllP.nil)) (AllP.mem
      (AllP.cons lg00LowPg_p808_2_0 AllP.nil)) (AllP.mem (AllP.cons lg00LowPg_p808_3_0 AllP.nil)))
    (forall_fin4 lg00LowPrt_p808_0 lg00LowPrt_p808_1 lg00LowPrt_p808_2 lg00LowPrt_p808_3)
    lg00LowSv_808

end KAM.LG00Cert
