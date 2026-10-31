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
public import KAM.LG00Cert.Low.D22
public import KAM.LG00Cert.Low.T1537
public import KAM.LG00Cert.Low.T1538
public import KAM.LG00Cert.Low.T1539
public import KAM.LG00Cert.Low.T1540
public import KAM.LG00Cert.Low.T1541
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Low stage, module 1542 (generated)

Pieces: Sv962 (decide), S962 (segment), Cvp963_0 (decide), Gp963_0_0 (group).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00LowSv_962 :
    partsSegOk lg00CkptLow lg00Jet.prog.ops lg00Cert.weight lg00Cert.cfgLow 962 5151 6214 ![([],
      0), ([], 0), (chunksPart lg00Cert.weight 128 87 [lg00LowCh_p962_2_0, lg00LowCh_p962_2_1,
      lg00LowCh_p962_2_2, lg00LowCh_p962_2_3, lg00LowCh_p962_2_4, lg00LowCh_p962_2_5]), ([], 0)] =
      true := by
  decide +kernel

theorem lg00SegLow_962 :
    lg00CkptLow.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00Cert.cfgLow
      lg00Cert.piEnc 962 = true :=
  segOk_of_partsSegOk (C := lg00CkptLow) (n := 2) (ops := lg00Jet.prog.ops)
    (K := lg00Cert.emb) (wit := lg00Cert.wit) (W := lg00Cert.weight)
    (cfg := lg00Cert.cfgLow) (pe := lg00Cert.piEnc) (j := 962)
    (a := 5151) (b := 6214) (len := 6241)
    (G := ![[[0]], [[0]], [[0], [1], [2]], [[0]]])
    (R := ![([], 0), ([], 0), (chunksPart lg00Cert.weight 128 87 [lg00LowCh_p962_2_0,
      lg00LowCh_p962_2_1, lg00LowCh_p962_2_2, lg00LowCh_p962_2_3, lg00LowCh_p962_2_4,
      lg00LowCh_p962_2_5]), ([], 0)])
    (by decide +kernel)
    (forall_fin4 lg00LowCv_p962_0 lg00LowCv_p962_1 lg00LowCv_p962_2 lg00LowCv_p962_3)
    (forall_fin4 (AllP.mem (AllP.cons lg00LowPg_p962_0_0 AllP.nil)) (AllP.mem (AllP.cons
      lg00LowPg_p962_1_0 AllP.nil)) (AllP.mem (AllP.cons lg00LowPg_p962_2_0 (AllP.cons
      lg00LowPg_p962_2_1 (AllP.cons lg00LowPg_p962_2_2 AllP.nil)))) (AllP.mem (AllP.cons
      lg00LowPg_p962_3_0 AllP.nil)))
    (forall_fin4 lg00LowPrt_p962_0 lg00LowPrt_p962_1 lg00LowPrt_p962_2 lg00LowPrt_p962_3)
    lg00LowSv_962

theorem lg00LowCv_p963_0 :
    coverOk lg00Cert.cfgLow [0, 6242] 0 [[0]] = true := by
  decide +kernel

theorem lg00LowPg_p963_0_0 :
    groupOk lg00Cert.cfgLow [0, 6242]
      ((lg00CkptLow.slotPair lg00Cert.weight 5151).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 6215).1.poly)
      0 [0] = true := by
  decide +kernel

end KAM.LG00Cert
