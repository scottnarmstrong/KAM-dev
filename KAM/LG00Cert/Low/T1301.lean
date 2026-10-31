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
public import KAM.LG00Cert.Low.T1296
public import KAM.LG00Cert.Low.T1297
public import KAM.LG00Cert.Low.T1298
public import KAM.LG00Cert.Low.T1299
public import KAM.LG00Cert.Low.T1300
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Low stage, module 1301 (generated)

Pieces: Sv795 (decide), S795 (segment), Cvp796_0 (decide), Gp796_0_0 (group).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00LowSv_795 :
    partsSegOk lg00CkptLow lg00Jet.prog.ops lg00Cert.weight lg00Cert.cfgLow 795 4559 5074
      ![(chunksPart lg00Cert.weight 128 87 [lg00LowCh_p795_0_0, lg00LowCh_p795_0_1,
      lg00LowCh_p795_0_2, lg00LowCh_p795_0_3, lg00LowCh_p795_0_4, lg00LowCh_p795_0_5]), ([], 0),
      ([], 0), ([], 0)] = true := by
  decide +kernel

theorem lg00SegLow_795 :
    lg00CkptLow.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00Cert.cfgLow
      lg00Cert.piEnc 795 = true :=
  segOk_of_partsSegOk (C := lg00CkptLow) (n := 2) (ops := lg00Jet.prog.ops)
    (K := lg00Cert.emb) (wit := lg00Cert.wit) (W := lg00Cert.weight)
    (cfg := lg00Cert.cfgLow) (pe := lg00Cert.piEnc) (j := 795)
    (a := 4559) (b := 5074) (len := 5089)
    (G := ![[[0], [1], [2]], [[0]], [[0]], [[0]]])
    (R := ![(chunksPart lg00Cert.weight 128 87 [lg00LowCh_p795_0_0, lg00LowCh_p795_0_1,
      lg00LowCh_p795_0_2, lg00LowCh_p795_0_3, lg00LowCh_p795_0_4, lg00LowCh_p795_0_5]), ([], 0),
      ([], 0), ([], 0)])
    (by decide +kernel)
    (forall_fin4 lg00LowCv_p795_0 lg00LowCv_p795_1 lg00LowCv_p795_2 lg00LowCv_p795_3)
    (forall_fin4 (AllP.mem (AllP.cons lg00LowPg_p795_0_0 (AllP.cons lg00LowPg_p795_0_1 (AllP.cons
      lg00LowPg_p795_0_2 AllP.nil)))) (AllP.mem (AllP.cons lg00LowPg_p795_1_0 AllP.nil)) (AllP.mem
      (AllP.cons lg00LowPg_p795_2_0 AllP.nil)) (AllP.mem (AllP.cons lg00LowPg_p795_3_0 AllP.nil)))
    (forall_fin4 lg00LowPrt_p795_0 lg00LowPrt_p795_1 lg00LowPrt_p795_2 lg00LowPrt_p795_3)
    lg00LowSv_795

theorem lg00LowCv_p796_0 :
    coverOk lg00Cert.cfgLow [0, 5090] 0 [[0]] = true := by
  decide +kernel

theorem lg00LowPg_p796_0_0 :
    groupOk lg00Cert.cfgLow [0, 5090]
      ((lg00CkptLow.slotPair lg00Cert.weight 4559).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 5075).1.poly)
      0 [0] = true := by
  decide +kernel

end KAM.LG00Cert
