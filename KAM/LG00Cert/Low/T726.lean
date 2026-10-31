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
public import KAM.LG00Cert.Low.D11
public import KAM.LG00Cert.Low.T722
public import KAM.LG00Cert.Low.T723
public import KAM.LG00Cert.Low.T724
public import KAM.LG00Cert.Low.T725
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Low stage, module 726 (generated)

Pieces: Sv423 (decide), S423 (segment), Cvp424_0 (decide), Gp424_0_0 (group).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00LowSv_423 :
    partsSegOk lg00CkptLow lg00Jet.prog.ops lg00Cert.weight lg00Cert.cfgLow 423 1779 2414 ![([],
      0), ([], 0), (chunksPart lg00Cert.weight 128 63 [lg00LowCh_p423_2_0, lg00LowCh_p423_2_1,
      lg00LowCh_p423_2_2]), ([], 0)] = true := by
  decide +kernel

theorem lg00SegLow_423 :
    lg00CkptLow.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00Cert.cfgLow
      lg00Cert.piEnc 423 = true :=
  segOk_of_partsSegOk (C := lg00CkptLow) (n := 2) (ops := lg00Jet.prog.ops)
    (K := lg00Cert.emb) (wit := lg00Cert.wit) (W := lg00Cert.weight)
    (cfg := lg00Cert.cfgLow) (pe := lg00Cert.piEnc) (j := 423)
    (a := 1779) (b := 2414) (len := 2445)
    (G := ![[[0]], [[0]], [[0], [1]], [[0]]])
    (R := ![([], 0), ([], 0), (chunksPart lg00Cert.weight 128 63 [lg00LowCh_p423_2_0,
      lg00LowCh_p423_2_1, lg00LowCh_p423_2_2]), ([], 0)])
    (by decide +kernel)
    (forall_fin4 lg00LowCv_p423_0 lg00LowCv_p423_1 lg00LowCv_p423_2 lg00LowCv_p423_3)
    (forall_fin4 (AllP.mem (AllP.cons lg00LowPg_p423_0_0 AllP.nil)) (AllP.mem (AllP.cons
      lg00LowPg_p423_1_0 AllP.nil)) (AllP.mem (AllP.cons lg00LowPg_p423_2_0 (AllP.cons
      lg00LowPg_p423_2_1 AllP.nil))) (AllP.mem (AllP.cons lg00LowPg_p423_3_0 AllP.nil)))
    (forall_fin4 lg00LowPrt_p423_0 lg00LowPrt_p423_1 lg00LowPrt_p423_2 lg00LowPrt_p423_3)
    lg00LowSv_423

theorem lg00LowCv_p424_0 :
    coverOk lg00Cert.cfgLow [0, 2446] 0 [[0]] = true := by
  decide +kernel

theorem lg00LowPg_p424_0_0 :
    groupOk lg00Cert.cfgLow [0, 2446]
      ((lg00CkptLow.slotPair lg00Cert.weight 1779).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 2415).1.poly)
      0 [0] = true := by
  decide +kernel

end KAM.LG00Cert
