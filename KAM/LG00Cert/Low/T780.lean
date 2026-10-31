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
public import KAM.LG00Cert.Low.D12
public import KAM.LG00Cert.Low.T777
public import KAM.LG00Cert.Low.T778
public import KAM.LG00Cert.Low.T779
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Low stage, module 780 (generated)

Pieces: Sv458 (decide), S458 (segment), Cvp459_0 (decide).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00LowSv_458 :
    partsSegOk lg00CkptLow lg00Jet.prog.ops lg00Cert.weight lg00Cert.cfgLow 458 2585 2705 ![([],
      0), ([], 0), (chunksPart lg00Cert.weight 128 58 [lg00LowCh_p458_2_0, lg00LowCh_p458_2_1,
      lg00LowCh_p458_2_2]), ([], 0)] = true := by
  decide +kernel

theorem lg00SegLow_458 :
    lg00CkptLow.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00Cert.cfgLow
      lg00Cert.piEnc 458 = true :=
  segOk_of_partsSegOk (C := lg00CkptLow) (n := 2) (ops := lg00Jet.prog.ops)
    (K := lg00Cert.emb) (wit := lg00Cert.wit) (W := lg00Cert.weight)
    (cfg := lg00Cert.cfgLow) (pe := lg00Cert.piEnc) (j := 458)
    (a := 2585) (b := 2705) (len := 2709)
    (G := ![[[0]], [[0]], [[0], [1]], [[0]]])
    (R := ![([], 0), ([], 0), (chunksPart lg00Cert.weight 128 58 [lg00LowCh_p458_2_0,
      lg00LowCh_p458_2_1, lg00LowCh_p458_2_2]), ([], 0)])
    (by decide +kernel)
    (forall_fin4 lg00LowCv_p458_0 lg00LowCv_p458_1 lg00LowCv_p458_2 lg00LowCv_p458_3)
    (forall_fin4 (AllP.mem (AllP.cons lg00LowPg_p458_0_0 AllP.nil)) (AllP.mem (AllP.cons
      lg00LowPg_p458_1_0 AllP.nil)) (AllP.mem (AllP.cons lg00LowPg_p458_2_0 (AllP.cons
      lg00LowPg_p458_2_1 AllP.nil))) (AllP.mem (AllP.cons lg00LowPg_p458_3_0 AllP.nil)))
    (forall_fin4 lg00LowPrt_p458_0 lg00LowPrt_p458_1 lg00LowPrt_p458_2 lg00LowPrt_p458_3)
    lg00LowSv_458

theorem lg00LowCv_p459_0 :
    coverOk lg00Cert.cfgLow [0, 2710] 0 [[0], [1]] = true := by
  decide +kernel

end KAM.LG00Cert
