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
public import KAM.LG00Cert.Low.D5
public import KAM.LG00Cert.Low.T286
public import KAM.LG00Cert.Low.T287
public import KAM.LG00Cert.Low.T288
public import KAM.LG00Cert.Low.T289
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Low stage, module 290 (generated)

Pieces: Rp155_3 (part), Sv155 (decide), S155 (segment), Cvp156_0 (decide).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00LowPrt_p155_3 :
    realPart lg00Cert.weight lg00Cert.cfgLow [0, 756]
      ((lg00CkptLow.slotPair lg00Cert.weight 406).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 729).1.poly)
      3 = some ([], 0) := by
  decide +kernel

theorem lg00LowSv_155 :
    partsSegOk lg00CkptLow lg00Jet.prog.ops lg00Cert.weight lg00Cert.cfgLow 155 406 729 ![([], 0),
      ([], 0), (chunksPart lg00Cert.weight 128 86 [lg00LowCh_p155_2_0, lg00LowCh_p155_2_1,
      lg00LowCh_p155_2_2, lg00LowCh_p155_2_3, lg00LowCh_p155_2_4, lg00LowCh_p155_2_5]), ([], 0)] =
      true := by
  decide +kernel

theorem lg00SegLow_155 :
    lg00CkptLow.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00Cert.cfgLow
      lg00Cert.piEnc 155 = true :=
  segOk_of_partsSegOk (C := lg00CkptLow) (n := 2) (ops := lg00Jet.prog.ops)
    (K := lg00Cert.emb) (wit := lg00Cert.wit) (W := lg00Cert.weight)
    (cfg := lg00Cert.cfgLow) (pe := lg00Cert.piEnc) (j := 155)
    (a := 406) (b := 729) (len := 756)
    (G := ![[[0]], [[0]], [[0], [1], [2]], [[0]]])
    (R := ![([], 0), ([], 0), (chunksPart lg00Cert.weight 128 86 [lg00LowCh_p155_2_0,
      lg00LowCh_p155_2_1, lg00LowCh_p155_2_2, lg00LowCh_p155_2_3, lg00LowCh_p155_2_4,
      lg00LowCh_p155_2_5]), ([], 0)])
    (by decide +kernel)
    (forall_fin4 lg00LowCv_p155_0 lg00LowCv_p155_1 lg00LowCv_p155_2 lg00LowCv_p155_3)
    (forall_fin4 (AllP.mem (AllP.cons lg00LowPg_p155_0_0 AllP.nil)) (AllP.mem (AllP.cons
      lg00LowPg_p155_1_0 AllP.nil)) (AllP.mem (AllP.cons lg00LowPg_p155_2_0 (AllP.cons
      lg00LowPg_p155_2_1 (AllP.cons lg00LowPg_p155_2_2 AllP.nil)))) (AllP.mem (AllP.cons
      lg00LowPg_p155_3_0 AllP.nil)))
    (forall_fin4 lg00LowPrt_p155_0 lg00LowPrt_p155_1 lg00LowPrt_p155_2 lg00LowPrt_p155_3)
    lg00LowSv_155

theorem lg00LowCv_p156_0 :
    coverOk lg00Cert.cfgLow [0, 757] 0 [[0]] = true := by
  decide +kernel

end KAM.LG00Cert
