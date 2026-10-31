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
public import KAM.LG00Cert.Low.D17
public import KAM.LG00Cert.Low.T1167
public import KAM.LG00Cert.Low.T1168
public import KAM.LG00Cert.Low.T1169
public import KAM.LG00Cert.Low.T1170
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Low stage, module 1171 (generated)

Pieces: Sv711 (decide), S711 (segment), Cvp712_0 (decide), Gp712_0_0 (group).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00LowSv_711 :
    partsSegOk lg00CkptLow lg00Jet.prog.ops lg00Cert.weight lg00Cert.cfgLow 711 3674 4468 ![([],
      0), ([], 0), (chunksPart lg00Cert.weight 128 63 [lg00LowCh_p711_2_0, lg00LowCh_p711_2_1,
      lg00LowCh_p711_2_2]), ([], 0)] = true := by
  decide +kernel

theorem lg00SegLow_711 :
    lg00CkptLow.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00Cert.cfgLow
      lg00Cert.piEnc 711 = true :=
  segOk_of_partsSegOk (C := lg00CkptLow) (n := 2) (ops := lg00Jet.prog.ops)
    (K := lg00Cert.emb) (wit := lg00Cert.wit) (W := lg00Cert.weight)
    (cfg := lg00Cert.cfgLow) (pe := lg00Cert.piEnc) (j := 711)
    (a := 3674) (b := 4468) (len := 4483)
    (G := ![[[0]], [[0]], [[0], [1]], [[0]]])
    (R := ![([], 0), ([], 0), (chunksPart lg00Cert.weight 128 63 [lg00LowCh_p711_2_0,
      lg00LowCh_p711_2_1, lg00LowCh_p711_2_2]), ([], 0)])
    (by decide +kernel)
    (forall_fin4 lg00LowCv_p711_0 lg00LowCv_p711_1 lg00LowCv_p711_2 lg00LowCv_p711_3)
    (forall_fin4 (AllP.mem (AllP.cons lg00LowPg_p711_0_0 AllP.nil)) (AllP.mem (AllP.cons
      lg00LowPg_p711_1_0 AllP.nil)) (AllP.mem (AllP.cons lg00LowPg_p711_2_0 (AllP.cons
      lg00LowPg_p711_2_1 AllP.nil))) (AllP.mem (AllP.cons lg00LowPg_p711_3_0 AllP.nil)))
    (forall_fin4 lg00LowPrt_p711_0 lg00LowPrt_p711_1 lg00LowPrt_p711_2 lg00LowPrt_p711_3)
    lg00LowSv_711

theorem lg00LowCv_p712_0 :
    coverOk lg00Cert.cfgLow [0, 4484] 0 [[0]] = true := by
  decide +kernel

theorem lg00LowPg_p712_0_0 :
    groupOk lg00Cert.cfgLow [0, 4484]
      ((lg00CkptLow.slotPair lg00Cert.weight 3674).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 4469).1.poly)
      0 [0] = true := by
  decide +kernel

end KAM.LG00Cert
