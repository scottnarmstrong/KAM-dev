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
public import KAM.LG00Cert.Low.D15
public import KAM.LG00Cert.Low.T1011
public import KAM.LG00Cert.Low.T1012
public import KAM.LG00Cert.Low.T1013
public import KAM.LG00Cert.Low.T1014
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Low stage, module 1015 (generated)

Pieces: Sv590 (decide), S590 (segment), Cvp591_0 (decide), Gp591_0_0 (group).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00LowSv_590 :
    partsSegOk lg00CkptLow lg00Jet.prog.ops lg00Cert.weight lg00Cert.cfgLow 590 3087 3602
      ![(chunksPart lg00Cert.weight 128 85 [lg00LowCh_p590_0_0, lg00LowCh_p590_0_1,
      lg00LowCh_p590_0_2, lg00LowCh_p590_0_3, lg00LowCh_p590_0_4]), ([], 0), ([], 0), ([], 0)] =
      true := by
  decide +kernel

theorem lg00SegLow_590 :
    lg00CkptLow.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00Cert.cfgLow
      lg00Cert.piEnc 590 = true :=
  segOk_of_partsSegOk (C := lg00CkptLow) (n := 2) (ops := lg00Jet.prog.ops)
    (K := lg00Cert.emb) (wit := lg00Cert.wit) (W := lg00Cert.weight)
    (cfg := lg00Cert.cfgLow) (pe := lg00Cert.piEnc) (j := 590)
    (a := 3087) (b := 3602) (len := 3617)
    (G := ![[[0], [1], [2]], [[0]], [[0]], [[0]]])
    (R := ![(chunksPart lg00Cert.weight 128 85 [lg00LowCh_p590_0_0, lg00LowCh_p590_0_1,
      lg00LowCh_p590_0_2, lg00LowCh_p590_0_3, lg00LowCh_p590_0_4]), ([], 0), ([], 0), ([], 0)])
    (by decide +kernel)
    (forall_fin4 lg00LowCv_p590_0 lg00LowCv_p590_1 lg00LowCv_p590_2 lg00LowCv_p590_3)
    (forall_fin4 (AllP.mem (AllP.cons lg00LowPg_p590_0_0 (AllP.cons lg00LowPg_p590_0_1 (AllP.cons
      lg00LowPg_p590_0_2 AllP.nil)))) (AllP.mem (AllP.cons lg00LowPg_p590_1_0 AllP.nil)) (AllP.mem
      (AllP.cons lg00LowPg_p590_2_0 AllP.nil)) (AllP.mem (AllP.cons lg00LowPg_p590_3_0 AllP.nil)))
    (forall_fin4 lg00LowPrt_p590_0 lg00LowPrt_p590_1 lg00LowPrt_p590_2 lg00LowPrt_p590_3)
    lg00LowSv_590

theorem lg00LowCv_p591_0 :
    coverOk lg00Cert.cfgLow [0, 3618] 0 [[0]] = true := by
  decide +kernel

theorem lg00LowPg_p591_0_0 :
    groupOk lg00Cert.cfgLow [0, 3618]
      ((lg00CkptLow.slotPair lg00Cert.weight 3087).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 3603).1.poly)
      0 [0] = true := by
  decide +kernel

end KAM.LG00Cert
