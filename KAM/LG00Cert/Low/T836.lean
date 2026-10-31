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
public import KAM.LG00Cert.Low.D13
public import KAM.LG00Cert.Low.T831
public import KAM.LG00Cert.Low.T832
public import KAM.LG00Cert.Low.T833
public import KAM.LG00Cert.Low.T835
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Low stage, module 836 (generated)

Pieces: Rp474_3 (part), Sv474 (decide), S474 (segment), Cvp475_0 (decide).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00LowPrt_p474_3 :
    realPart lg00Cert.weight lg00Cert.cfgLow [0, 2774]
      ((lg00CkptLow.slotPair lg00Cert.weight 2773).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 2773).1.poly)
      3 = some ([], 0) := by
  decide +kernel

theorem lg00LowSv_474 :
    partsSegOk lg00CkptLow lg00Jet.prog.ops lg00Cert.weight lg00Cert.cfgLow 474 2773 2773
      ![(chunksPart lg00Cert.weight 128 104 [lg00LowCh_p474_0_0, lg00LowCh_p474_0_1,
      lg00LowCh_p474_0_2, lg00LowCh_p474_0_3, lg00LowCh_p474_0_4, lg00LowCh_p474_0_5,
      lg00LowCh_p474_0_6, lg00LowCh_p474_0_7]), ([], 0), ([], 0), ([], 0)] = true := by
  decide +kernel

theorem lg00SegLow_474 :
    lg00CkptLow.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00Cert.cfgLow
      lg00Cert.piEnc 474 = true :=
  segOk_of_partsSegOk (C := lg00CkptLow) (n := 2) (ops := lg00Jet.prog.ops)
    (K := lg00Cert.emb) (wit := lg00Cert.wit) (W := lg00Cert.weight)
    (cfg := lg00Cert.cfgLow) (pe := lg00Cert.piEnc) (j := 474)
    (a := 2773) (b := 2773) (len := 2774)
    (G := ![[[0], [1], [2]], [[0]], [[0]], [[0]]])
    (R := ![(chunksPart lg00Cert.weight 128 104 [lg00LowCh_p474_0_0, lg00LowCh_p474_0_1,
      lg00LowCh_p474_0_2, lg00LowCh_p474_0_3, lg00LowCh_p474_0_4, lg00LowCh_p474_0_5,
      lg00LowCh_p474_0_6, lg00LowCh_p474_0_7]), ([], 0), ([], 0), ([], 0)])
    (by decide +kernel)
    (forall_fin4 lg00LowCv_p474_0 lg00LowCv_p474_1 lg00LowCv_p474_2 lg00LowCv_p474_3)
    (forall_fin4 (AllP.mem (AllP.cons lg00LowPg_p474_0_0 (AllP.cons lg00LowPg_p474_0_1 (AllP.cons
      lg00LowPg_p474_0_2 AllP.nil)))) (AllP.mem (AllP.cons lg00LowPg_p474_1_0 AllP.nil)) (AllP.mem
      (AllP.cons lg00LowPg_p474_2_0 AllP.nil)) (AllP.mem (AllP.cons lg00LowPg_p474_3_0 AllP.nil)))
    (forall_fin4 lg00LowPrt_p474_0 lg00LowPrt_p474_1 lg00LowPrt_p474_2 lg00LowPrt_p474_3)
    lg00LowSv_474

theorem lg00LowCv_p475_0 :
    coverOk lg00Cert.cfgLow [0, 2775] 0 [[0], [1]] = true := by
  decide +kernel

end KAM.LG00Cert
