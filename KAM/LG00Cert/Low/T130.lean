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
public import KAM.LG00Cert.Low.D2
public import KAM.LG00Cert.Low.T127
public import KAM.LG00Cert.Low.T128
public import KAM.LG00Cert.Low.T129
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Low stage, module 130 (generated)

Pieces: Rp72_3 (part), Sv72 (decide), S72 (segment), Cvp73_0 (decide).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00LowPrt_p72_3 :
    realPart lg00Cert.weight lg00Cert.cfgLow [0, 312]
      ((lg00CkptLow.slotPair lg00Cert.weight 186).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 307).1.poly)
      3 = some ([], 0) := by
  decide +kernel

theorem lg00LowSv_72 :
    partsSegOk lg00CkptLow lg00Jet.prog.ops lg00Cert.weight lg00Cert.cfgLow 72 186 307
      ![(chunksPart lg00Cert.weight 128 54 [lg00LowCh_p72_0_0, lg00LowCh_p72_0_1,
      lg00LowCh_p72_0_2]), ([], 0), ([], 0), ([], 0)] = true := by
  decide +kernel

theorem lg00SegLow_72 :
    lg00CkptLow.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00Cert.cfgLow
      lg00Cert.piEnc 72 = true :=
  segOk_of_partsSegOk (C := lg00CkptLow) (n := 2) (ops := lg00Jet.prog.ops)
    (K := lg00Cert.emb) (wit := lg00Cert.wit) (W := lg00Cert.weight)
    (cfg := lg00Cert.cfgLow) (pe := lg00Cert.piEnc) (j := 72)
    (a := 186) (b := 307) (len := 312)
    (G := ![[[0], [1]], [[0]], [[0]], [[0]]])
    (R := ![(chunksPart lg00Cert.weight 128 54 [lg00LowCh_p72_0_0, lg00LowCh_p72_0_1,
      lg00LowCh_p72_0_2]), ([], 0), ([], 0), ([], 0)])
    (by decide +kernel)
    (forall_fin4 lg00LowCv_p72_0 lg00LowCv_p72_1 lg00LowCv_p72_2 lg00LowCv_p72_3)
    (forall_fin4 (AllP.mem (AllP.cons lg00LowPg_p72_0_0 (AllP.cons lg00LowPg_p72_0_1 AllP.nil)))
      (AllP.mem (AllP.cons lg00LowPg_p72_1_0 AllP.nil)) (AllP.mem (AllP.cons lg00LowPg_p72_2_0
      AllP.nil)) (AllP.mem (AllP.cons lg00LowPg_p72_3_0 AllP.nil)))
    (forall_fin4 lg00LowPrt_p72_0 lg00LowPrt_p72_1 lg00LowPrt_p72_2 lg00LowPrt_p72_3)
    lg00LowSv_72

theorem lg00LowCv_p73_0 :
    coverOk lg00Cert.cfgLow [0, 313] 0 [[0]] = true := by
  decide +kernel

end KAM.LG00Cert
