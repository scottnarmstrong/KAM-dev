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
public import KAM.LG00Cert.Low.D9
public import KAM.LG00Cert.Low.T550
public import KAM.LG00Cert.Low.T551
public import KAM.LG00Cert.Low.T552
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Low stage, module 553 (generated)

Pieces: Rp313_3 (part), Sv313 (decide), S313 (segment), Cvp314_0 (decide).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00LowPrt_p313_3 :
    realPart lg00Cert.weight lg00Cert.cfgLow [0, 1777]
      ((lg00CkptLow.slotPair lg00Cert.weight 1763).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 1776).1.poly)
      3 = some ([], 0) := by
  decide +kernel

theorem lg00LowSv_313 :
    partsSegOk lg00CkptLow lg00Jet.prog.ops lg00Cert.weight lg00Cert.cfgLow 313 1763 1776
      ![(chunksPart lg00Cert.weight 128 54 [lg00LowCh_p313_0_0, lg00LowCh_p313_0_1]), ([], 0), ([],
      0), ([], 0)] = true := by
  decide +kernel

theorem lg00SegLow_313 :
    lg00CkptLow.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00Cert.cfgLow
      lg00Cert.piEnc 313 = true :=
  segOk_of_partsSegOk (C := lg00CkptLow) (n := 2) (ops := lg00Jet.prog.ops)
    (K := lg00Cert.emb) (wit := lg00Cert.wit) (W := lg00Cert.weight)
    (cfg := lg00Cert.cfgLow) (pe := lg00Cert.piEnc) (j := 313)
    (a := 1763) (b := 1776) (len := 1777)
    (G := ![[[0], [1]], [[0]], [[0]], [[0]]])
    (R := ![(chunksPart lg00Cert.weight 128 54 [lg00LowCh_p313_0_0, lg00LowCh_p313_0_1]), ([], 0),
      ([], 0), ([], 0)])
    (by decide +kernel)
    (forall_fin4 lg00LowCv_p313_0 lg00LowCv_p313_1 lg00LowCv_p313_2 lg00LowCv_p313_3)
    (forall_fin4 (AllP.mem (AllP.cons lg00LowPg_p313_0_0 (AllP.cons lg00LowPg_p313_0_1 AllP.nil)))
      (AllP.mem (AllP.cons lg00LowPg_p313_1_0 AllP.nil)) (AllP.mem (AllP.cons lg00LowPg_p313_2_0
      AllP.nil)) (AllP.mem (AllP.cons lg00LowPg_p313_3_0 AllP.nil)))
    (forall_fin4 lg00LowPrt_p313_0 lg00LowPrt_p313_1 lg00LowPrt_p313_2 lg00LowPrt_p313_3)
    lg00LowSv_313

theorem lg00LowCv_p314_0 :
    coverOk lg00Cert.cfgLow [0, 1778] 0 [[0], [1], [2]] = true := by
  decide +kernel

end KAM.LG00Cert
