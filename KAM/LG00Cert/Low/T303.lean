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
public import KAM.LG00Cert.Low.T299
public import KAM.LG00Cert.Low.T300
public import KAM.LG00Cert.Low.T301
public import KAM.LG00Cert.Low.T302
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Low stage, module 303 (generated)

Pieces: Rp159_3 (part), Sv159 (decide), S159 (segment).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00LowPrt_p159_3 :
    realPart lg00Cert.weight lg00Cert.cfgLow [0, 760]
      ((lg00CkptLow.slotPair lg00Cert.weight 407).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 730).1.poly)
      3 = some ([], 0) := by
  decide +kernel

theorem lg00LowSv_159 :
    partsSegOk lg00CkptLow lg00Jet.prog.ops lg00Cert.weight lg00Cert.cfgLow 159 407 730 ![([], 0),
      ([], 0), (chunksPart lg00Cert.weight 128 86 [lg00LowCh_p159_2_0, lg00LowCh_p159_2_1,
      lg00LowCh_p159_2_2, lg00LowCh_p159_2_3, lg00LowCh_p159_2_4, lg00LowCh_p159_2_5]), ([], 0)] =
      true := by
  decide +kernel

theorem lg00SegLow_159 :
    lg00CkptLow.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00Cert.cfgLow
      lg00Cert.piEnc 159 = true :=
  segOk_of_partsSegOk (C := lg00CkptLow) (n := 2) (ops := lg00Jet.prog.ops)
    (K := lg00Cert.emb) (wit := lg00Cert.wit) (W := lg00Cert.weight)
    (cfg := lg00Cert.cfgLow) (pe := lg00Cert.piEnc) (j := 159)
    (a := 407) (b := 730) (len := 760)
    (G := ![[[0]], [[0]], [[0], [1], [2]], [[0]]])
    (R := ![([], 0), ([], 0), (chunksPart lg00Cert.weight 128 86 [lg00LowCh_p159_2_0,
      lg00LowCh_p159_2_1, lg00LowCh_p159_2_2, lg00LowCh_p159_2_3, lg00LowCh_p159_2_4,
      lg00LowCh_p159_2_5]), ([], 0)])
    (by decide +kernel)
    (forall_fin4 lg00LowCv_p159_0 lg00LowCv_p159_1 lg00LowCv_p159_2 lg00LowCv_p159_3)
    (forall_fin4 (AllP.mem (AllP.cons lg00LowPg_p159_0_0 AllP.nil)) (AllP.mem (AllP.cons
      lg00LowPg_p159_1_0 AllP.nil)) (AllP.mem (AllP.cons lg00LowPg_p159_2_0 (AllP.cons
      lg00LowPg_p159_2_1 (AllP.cons lg00LowPg_p159_2_2 AllP.nil)))) (AllP.mem (AllP.cons
      lg00LowPg_p159_3_0 AllP.nil)))
    (forall_fin4 lg00LowPrt_p159_0 lg00LowPrt_p159_1 lg00LowPrt_p159_2 lg00LowPrt_p159_3)
    lg00LowSv_159

end KAM.LG00Cert
