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
public import KAM.LG00Cert.Low.D7
public import KAM.LG00Cert.Low.T475
public import KAM.LG00Cert.Low.T476
public import KAM.LG00Cert.Low.T477
public import KAM.LG00Cert.Low.T478
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Low stage, module 479 (generated)

Pieces: Sv278 (decide), S278 (segment), Cvp279_0 (decide), Gp279_0_0 (group).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00LowSv_278 :
    partsSegOk lg00CkptLow lg00Jet.prog.ops lg00Cert.weight lg00Cert.cfgLow 278 851 1486 ![([], 0),
      ([], 0), (chunksPart lg00Cert.weight 128 60 [lg00LowCh_p278_2_0, lg00LowCh_p278_2_1,
      lg00LowCh_p278_2_2]), ([], 0)] = true := by
  decide +kernel

theorem lg00SegLow_278 :
    lg00CkptLow.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00Cert.cfgLow
      lg00Cert.piEnc 278 = true :=
  segOk_of_partsSegOk (C := lg00CkptLow) (n := 2) (ops := lg00Jet.prog.ops)
    (K := lg00Cert.emb) (wit := lg00Cert.wit) (W := lg00Cert.weight)
    (cfg := lg00Cert.cfgLow) (pe := lg00Cert.piEnc) (j := 278)
    (a := 851) (b := 1486) (len := 1516)
    (G := ![[[0]], [[0]], [[0], [1]], [[0]]])
    (R := ![([], 0), ([], 0), (chunksPart lg00Cert.weight 128 60 [lg00LowCh_p278_2_0,
      lg00LowCh_p278_2_1, lg00LowCh_p278_2_2]), ([], 0)])
    (by decide +kernel)
    (forall_fin4 lg00LowCv_p278_0 lg00LowCv_p278_1 lg00LowCv_p278_2 lg00LowCv_p278_3)
    (forall_fin4 (AllP.mem (AllP.cons lg00LowPg_p278_0_0 AllP.nil)) (AllP.mem (AllP.cons
      lg00LowPg_p278_1_0 AllP.nil)) (AllP.mem (AllP.cons lg00LowPg_p278_2_0 (AllP.cons
      lg00LowPg_p278_2_1 AllP.nil))) (AllP.mem (AllP.cons lg00LowPg_p278_3_0 AllP.nil)))
    (forall_fin4 lg00LowPrt_p278_0 lg00LowPrt_p278_1 lg00LowPrt_p278_2 lg00LowPrt_p278_3)
    lg00LowSv_278

theorem lg00LowCv_p279_0 :
    coverOk lg00Cert.cfgLow [0, 1517] 0 [[0]] = true := by
  decide +kernel

theorem lg00LowPg_p279_0_0 :
    groupOk lg00Cert.cfgLow [0, 1517]
      ((lg00CkptLow.slotPair lg00Cert.weight 851).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 1487).1.poly)
      0 [0] = true := by
  decide +kernel

end KAM.LG00Cert
