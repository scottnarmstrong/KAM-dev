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
public import KAM.LG00Cert.Low.D8
public import KAM.LG00Cert.Low.T495
public import KAM.LG00Cert.Low.T496
public import KAM.LG00Cert.Low.T497
public import KAM.LG00Cert.Low.T498
public import KAM.LG00Cert.Low.T499
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Low stage, module 500 (generated)

Pieces: Sv285 (decide), S285 (segment).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00LowSv_285 :
    partsSegOk lg00CkptLow lg00Jet.prog.ops lg00Cert.weight lg00Cert.cfgLow 285 1648 1646
      ![(chunksPart lg00Cert.weight 128 78 [lg00LowCh_p285_0_0, lg00LowCh_p285_0_1,
      lg00LowCh_p285_0_2, lg00LowCh_p285_0_3, lg00LowCh_p285_0_4]), ([], 0), ([], 0), ([], 0)] =
      true := by
  decide +kernel

theorem lg00SegLow_285 :
    lg00CkptLow.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00Cert.cfgLow
      lg00Cert.piEnc 285 = true :=
  segOk_of_partsSegOk (C := lg00CkptLow) (n := 2) (ops := lg00Jet.prog.ops)
    (K := lg00Cert.emb) (wit := lg00Cert.wit) (W := lg00Cert.weight)
    (cfg := lg00Cert.cfgLow) (pe := lg00Cert.piEnc) (j := 285)
    (a := 1648) (b := 1646) (len := 1650)
    (G := ![[[0], [1], [2]], [[0]], [[0]], [[0]]])
    (R := ![(chunksPart lg00Cert.weight 128 78 [lg00LowCh_p285_0_0, lg00LowCh_p285_0_1,
      lg00LowCh_p285_0_2, lg00LowCh_p285_0_3, lg00LowCh_p285_0_4]), ([], 0), ([], 0), ([], 0)])
    (by decide +kernel)
    (forall_fin4 lg00LowCv_p285_0 lg00LowCv_p285_1 lg00LowCv_p285_2 lg00LowCv_p285_3)
    (forall_fin4 (AllP.mem (AllP.cons lg00LowPg_p285_0_0 (AllP.cons lg00LowPg_p285_0_1 (AllP.cons
      lg00LowPg_p285_0_2 AllP.nil)))) (AllP.mem (AllP.cons lg00LowPg_p285_1_0 AllP.nil)) (AllP.mem
      (AllP.cons lg00LowPg_p285_2_0 AllP.nil)) (AllP.mem (AllP.cons lg00LowPg_p285_3_0 AllP.nil)))
    (forall_fin4 lg00LowPrt_p285_0 lg00LowPrt_p285_1 lg00LowPrt_p285_2 lg00LowPrt_p285_3)
    lg00LowSv_285

end KAM.LG00Cert
