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
public import KAM.LG00Cert.Low.D9
public import KAM.LG00Cert.Low.T538
public import KAM.LG00Cert.Low.T539
public import KAM.LG00Cert.Low.T540
public import KAM.LG00Cert.Low.T541
public import KAM.LG00Cert.Low.T542
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Low stage, module 543 (generated)

Pieces: Sv306 (decide), S306 (segment).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00LowSv_306 :
    partsSegOk lg00CkptLow lg00Jet.prog.ops lg00Cert.weight lg00Cert.cfgLow 306 1653 1726 ![([],
      0), ([], 0), (chunksPart lg00Cert.weight 128 87 [lg00LowCh_p306_2_0, lg00LowCh_p306_2_1,
      lg00LowCh_p306_2_2, lg00LowCh_p306_2_3, lg00LowCh_p306_2_4, lg00LowCh_p306_2_5]), ([], 0)] =
      true := by
  decide +kernel

theorem lg00SegLow_306 :
    lg00CkptLow.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00Cert.cfgLow
      lg00Cert.piEnc 306 = true :=
  segOk_of_partsSegOk (C := lg00CkptLow) (n := 2) (ops := lg00Jet.prog.ops)
    (K := lg00Cert.emb) (wit := lg00Cert.wit) (W := lg00Cert.weight)
    (cfg := lg00Cert.cfgLow) (pe := lg00Cert.piEnc) (j := 306)
    (a := 1653) (b := 1726) (len := 1734)
    (G := ![[[0]], [[0]], [[0], [1], [2]], [[0]]])
    (R := ![([], 0), ([], 0), (chunksPart lg00Cert.weight 128 87 [lg00LowCh_p306_2_0,
      lg00LowCh_p306_2_1, lg00LowCh_p306_2_2, lg00LowCh_p306_2_3, lg00LowCh_p306_2_4,
      lg00LowCh_p306_2_5]), ([], 0)])
    (by decide +kernel)
    (forall_fin4 lg00LowCv_p306_0 lg00LowCv_p306_1 lg00LowCv_p306_2 lg00LowCv_p306_3)
    (forall_fin4 (AllP.mem (AllP.cons lg00LowPg_p306_0_0 AllP.nil)) (AllP.mem (AllP.cons
      lg00LowPg_p306_1_0 AllP.nil)) (AllP.mem (AllP.cons lg00LowPg_p306_2_0 (AllP.cons
      lg00LowPg_p306_2_1 (AllP.cons lg00LowPg_p306_2_2 AllP.nil)))) (AllP.mem (AllP.cons
      lg00LowPg_p306_3_0 AllP.nil)))
    (forall_fin4 lg00LowPrt_p306_0 lg00LowPrt_p306_1 lg00LowPrt_p306_2 lg00LowPrt_p306_3)
    lg00LowSv_306

end KAM.LG00Cert
