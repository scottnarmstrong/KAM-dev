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
public import KAM.LG00Cert.Low.T700
public import KAM.LG00Cert.Low.T701
public import KAM.LG00Cert.Low.T702
public import KAM.LG00Cert.Low.T703
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Low stage, module 704 (generated)

Pieces: Sv418 (decide), S418 (segment), Cvp419_0 (decide), Gp419_0_0 (group).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00LowSv_418 :
    partsSegOk lg00CkptLow lg00Jet.prog.ops lg00Cert.weight lg00Cert.cfgLow 418 1779 2415 ![([],
      0), ([], 0), (chunksPart lg00Cert.weight 128 63 [lg00LowCh_p418_2_0, lg00LowCh_p418_2_1,
      lg00LowCh_p418_2_2]), ([], 0)] = true := by
  decide +kernel

theorem lg00SegLow_418 :
    lg00CkptLow.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00Cert.cfgLow
      lg00Cert.piEnc 418 = true :=
  segOk_of_partsSegOk (C := lg00CkptLow) (n := 2) (ops := lg00Jet.prog.ops)
    (K := lg00Cert.emb) (wit := lg00Cert.wit) (W := lg00Cert.weight)
    (cfg := lg00Cert.cfgLow) (pe := lg00Cert.piEnc) (j := 418)
    (a := 1779) (b := 2415) (len := 2440)
    (G := ![[[0]], [[0]], [[0], [1]], [[0]]])
    (R := ![([], 0), ([], 0), (chunksPart lg00Cert.weight 128 63 [lg00LowCh_p418_2_0,
      lg00LowCh_p418_2_1, lg00LowCh_p418_2_2]), ([], 0)])
    (by decide +kernel)
    (forall_fin4 lg00LowCv_p418_0 lg00LowCv_p418_1 lg00LowCv_p418_2 lg00LowCv_p418_3)
    (forall_fin4 (AllP.mem (AllP.cons lg00LowPg_p418_0_0 AllP.nil)) (AllP.mem (AllP.cons
      lg00LowPg_p418_1_0 AllP.nil)) (AllP.mem (AllP.cons lg00LowPg_p418_2_0 (AllP.cons
      lg00LowPg_p418_2_1 AllP.nil))) (AllP.mem (AllP.cons lg00LowPg_p418_3_0 AllP.nil)))
    (forall_fin4 lg00LowPrt_p418_0 lg00LowPrt_p418_1 lg00LowPrt_p418_2 lg00LowPrt_p418_3)
    lg00LowSv_418

theorem lg00LowCv_p419_0 :
    coverOk lg00Cert.cfgLow [0, 2441] 0 [[0]] = true := by
  decide +kernel

theorem lg00LowPg_p419_0_0 :
    groupOk lg00Cert.cfgLow [0, 2441]
      ((lg00CkptLow.slotPair lg00Cert.weight 1778).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 2414).1.poly)
      0 [0] = true := by
  decide +kernel

end KAM.LG00Cert
