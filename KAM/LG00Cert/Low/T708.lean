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
public import KAM.LG00Cert.Low.D10
public import KAM.LG00Cert.Low.T704
public import KAM.LG00Cert.Low.T705
public import KAM.LG00Cert.Low.T706
public import KAM.LG00Cert.Low.T707
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Low stage, module 708 (generated)

Pieces: Sv419 (decide), S419 (segment), Cvp420_0 (decide), Gp420_0_0 (group).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00LowSv_419 :
    partsSegOk lg00CkptLow lg00Jet.prog.ops lg00Cert.weight lg00Cert.cfgLow 419 1778 2414 ![([],
      0), ([], 0), (chunksPart lg00Cert.weight 128 60 [lg00LowCh_p419_2_0, lg00LowCh_p419_2_1,
      lg00LowCh_p419_2_2]), ([], 0)] = true := by
  decide +kernel

theorem lg00SegLow_419 :
    lg00CkptLow.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00Cert.cfgLow
      lg00Cert.piEnc 419 = true :=
  segOk_of_partsSegOk (C := lg00CkptLow) (n := 2) (ops := lg00Jet.prog.ops)
    (K := lg00Cert.emb) (wit := lg00Cert.wit) (W := lg00Cert.weight)
    (cfg := lg00Cert.cfgLow) (pe := lg00Cert.piEnc) (j := 419)
    (a := 1778) (b := 2414) (len := 2441)
    (G := ![[[0]], [[0]], [[0], [1]], [[0]]])
    (R := ![([], 0), ([], 0), (chunksPart lg00Cert.weight 128 60 [lg00LowCh_p419_2_0,
      lg00LowCh_p419_2_1, lg00LowCh_p419_2_2]), ([], 0)])
    (by decide +kernel)
    (forall_fin4 lg00LowCv_p419_0 lg00LowCv_p419_1 lg00LowCv_p419_2 lg00LowCv_p419_3)
    (forall_fin4 (AllP.mem (AllP.cons lg00LowPg_p419_0_0 AllP.nil)) (AllP.mem (AllP.cons
      lg00LowPg_p419_1_0 AllP.nil)) (AllP.mem (AllP.cons lg00LowPg_p419_2_0 (AllP.cons
      lg00LowPg_p419_2_1 AllP.nil))) (AllP.mem (AllP.cons lg00LowPg_p419_3_0 AllP.nil)))
    (forall_fin4 lg00LowPrt_p419_0 lg00LowPrt_p419_1 lg00LowPrt_p419_2 lg00LowPrt_p419_3)
    lg00LowSv_419

theorem lg00LowCv_p420_0 :
    coverOk lg00Cert.cfgLow [0, 2442] 0 [[0]] = true := by
  decide +kernel

theorem lg00LowPg_p420_0_0 :
    groupOk lg00Cert.cfgLow [0, 2442]
      ((lg00CkptLow.slotPair lg00Cert.weight 1778).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 2415).1.poly)
      0 [0] = true := by
  decide +kernel

end KAM.LG00Cert
