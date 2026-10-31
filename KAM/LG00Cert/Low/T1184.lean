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
public import KAM.LG00Cert.Low.D17
public import KAM.LG00Cert.Low.T1180
public import KAM.LG00Cert.Low.T1181
public import KAM.LG00Cert.Low.T1182
public import KAM.LG00Cert.Low.T1183
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Low stage, module 1184 (generated)

Pieces: Sv714 (decide), S714 (segment), Cvp715_0 (decide).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00LowSv_714 :
    partsSegOk lg00CkptLow lg00Jet.prog.ops lg00Cert.weight lg00Cert.cfgLow 714 3674 4470
      ![(chunksPart lg00Cert.weight 128 63 [lg00LowCh_p714_0_0, lg00LowCh_p714_0_1,
      lg00LowCh_p714_0_2]), ([], 0), ([], 0), ([], 0)] = true := by
  decide +kernel

theorem lg00SegLow_714 :
    lg00CkptLow.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00Cert.cfgLow
      lg00Cert.piEnc 714 = true :=
  segOk_of_partsSegOk (C := lg00CkptLow) (n := 2) (ops := lg00Jet.prog.ops)
    (K := lg00Cert.emb) (wit := lg00Cert.wit) (W := lg00Cert.weight)
    (cfg := lg00Cert.cfgLow) (pe := lg00Cert.piEnc) (j := 714)
    (a := 3674) (b := 4470) (len := 4486)
    (G := ![[[0], [1]], [[0]], [[0]], [[0]]])
    (R := ![(chunksPart lg00Cert.weight 128 63 [lg00LowCh_p714_0_0, lg00LowCh_p714_0_1,
      lg00LowCh_p714_0_2]), ([], 0), ([], 0), ([], 0)])
    (by decide +kernel)
    (forall_fin4 lg00LowCv_p714_0 lg00LowCv_p714_1 lg00LowCv_p714_2 lg00LowCv_p714_3)
    (forall_fin4 (AllP.mem (AllP.cons lg00LowPg_p714_0_0 (AllP.cons lg00LowPg_p714_0_1 AllP.nil)))
      (AllP.mem (AllP.cons lg00LowPg_p714_1_0 AllP.nil)) (AllP.mem (AllP.cons lg00LowPg_p714_2_0
      AllP.nil)) (AllP.mem (AllP.cons lg00LowPg_p714_3_0 AllP.nil)))
    (forall_fin4 lg00LowPrt_p714_0 lg00LowPrt_p714_1 lg00LowPrt_p714_2 lg00LowPrt_p714_3)
    lg00LowSv_714

theorem lg00LowCv_p715_0 :
    coverOk lg00Cert.cfgLow [0, 4487] 0 [[0], [1]] = true := by
  decide +kernel

end KAM.LG00Cert
