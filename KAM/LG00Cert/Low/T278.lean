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
public import KAM.LG00Cert.Low.D4
public import KAM.LG00Cert.Low.T274
public import KAM.LG00Cert.Low.T275
public import KAM.LG00Cert.Low.T276
public import KAM.LG00Cert.Low.T277
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Low stage, module 278 (generated)

Pieces: Sv152 (decide), S152 (segment), Cvp153_0 (decide), Gp153_0_0 (group).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00LowSv_152 :
    partsSegOk lg00CkptLow lg00Jet.prog.ops lg00Cert.weight lg00Cert.cfgLow 152 405 734
      ![(chunksPart lg00Cert.weight 128 63 [lg00LowCh_p152_0_0, lg00LowCh_p152_0_1,
      lg00LowCh_p152_0_2]), ([], 0), ([], 0), ([], 0)] = true := by
  decide +kernel

theorem lg00SegLow_152 :
    lg00CkptLow.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00Cert.cfgLow
      lg00Cert.piEnc 152 = true :=
  segOk_of_partsSegOk (C := lg00CkptLow) (n := 2) (ops := lg00Jet.prog.ops)
    (K := lg00Cert.emb) (wit := lg00Cert.wit) (W := lg00Cert.weight)
    (cfg := lg00Cert.cfgLow) (pe := lg00Cert.piEnc) (j := 152)
    (a := 405) (b := 734) (len := 753)
    (G := ![[[0], [1]], [[0]], [[0]], [[0]]])
    (R := ![(chunksPart lg00Cert.weight 128 63 [lg00LowCh_p152_0_0, lg00LowCh_p152_0_1,
      lg00LowCh_p152_0_2]), ([], 0), ([], 0), ([], 0)])
    (by decide +kernel)
    (forall_fin4 lg00LowCv_p152_0 lg00LowCv_p152_1 lg00LowCv_p152_2 lg00LowCv_p152_3)
    (forall_fin4 (AllP.mem (AllP.cons lg00LowPg_p152_0_0 (AllP.cons lg00LowPg_p152_0_1 AllP.nil)))
      (AllP.mem (AllP.cons lg00LowPg_p152_1_0 AllP.nil)) (AllP.mem (AllP.cons lg00LowPg_p152_2_0
      AllP.nil)) (AllP.mem (AllP.cons lg00LowPg_p152_3_0 AllP.nil)))
    (forall_fin4 lg00LowPrt_p152_0 lg00LowPrt_p152_1 lg00LowPrt_p152_2 lg00LowPrt_p152_3)
    lg00LowSv_152

theorem lg00LowCv_p153_0 :
    coverOk lg00Cert.cfgLow [0, 754] 0 [[0]] = true := by
  decide +kernel

theorem lg00LowPg_p153_0_0 :
    groupOk lg00Cert.cfgLow [0, 754]
      ((lg00CkptLow.slotPair lg00Cert.weight 406).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 730).1.poly)
      0 [0] = true := by
  decide +kernel

end KAM.LG00Cert
