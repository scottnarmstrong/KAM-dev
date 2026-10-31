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
public import KAM.LG00Cert.Low.D1
public import KAM.LG00Cert.Low.T65
public import KAM.LG00Cert.Low.T66
public import KAM.LG00Cert.Low.T67
public import KAM.LG00Cert.Low.T68
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Low stage, module 69 (generated)

Pieces: Rp36_3 (part), Sv36 (decide), S36 (segment), Cvp37_0 (decide).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00LowPrt_p36_3 :
    realPart lg00Cert.weight lg00Cert.cfgLow [0, 149]
      ((lg00CkptLow.slotPair lg00Cert.weight 69).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 142).1.poly)
      3 = some ([], 0) := by
  decide +kernel

theorem lg00LowSv_36 :
    partsSegOk lg00CkptLow lg00Jet.prog.ops lg00Cert.weight lg00Cert.cfgLow 36 69 142 ![([], 0),
      ([], 0), (chunksPart lg00Cert.weight 128 83 [lg00LowCh_p36_2_0, lg00LowCh_p36_2_1,
      lg00LowCh_p36_2_2, lg00LowCh_p36_2_3, lg00LowCh_p36_2_4]), ([], 0)] = true := by
  decide +kernel

theorem lg00SegLow_36 :
    lg00CkptLow.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00Cert.cfgLow
      lg00Cert.piEnc 36 = true :=
  segOk_of_partsSegOk (C := lg00CkptLow) (n := 2) (ops := lg00Jet.prog.ops)
    (K := lg00Cert.emb) (wit := lg00Cert.wit) (W := lg00Cert.weight)
    (cfg := lg00Cert.cfgLow) (pe := lg00Cert.piEnc) (j := 36)
    (a := 69) (b := 142) (len := 149)
    (G := ![[[0]], [[0]], [[0], [1], [2]], [[0]]])
    (R := ![([], 0), ([], 0), (chunksPart lg00Cert.weight 128 83 [lg00LowCh_p36_2_0,
      lg00LowCh_p36_2_1, lg00LowCh_p36_2_2, lg00LowCh_p36_2_3, lg00LowCh_p36_2_4]), ([], 0)])
    (by decide +kernel)
    (forall_fin4 lg00LowCv_p36_0 lg00LowCv_p36_1 lg00LowCv_p36_2 lg00LowCv_p36_3)
    (forall_fin4 (AllP.mem (AllP.cons lg00LowPg_p36_0_0 AllP.nil)) (AllP.mem (AllP.cons
      lg00LowPg_p36_1_0 AllP.nil)) (AllP.mem (AllP.cons lg00LowPg_p36_2_0 (AllP.cons
      lg00LowPg_p36_2_1 (AllP.cons lg00LowPg_p36_2_2 AllP.nil)))) (AllP.mem (AllP.cons
      lg00LowPg_p36_3_0 AllP.nil)))
    (forall_fin4 lg00LowPrt_p36_0 lg00LowPrt_p36_1 lg00LowPrt_p36_2 lg00LowPrt_p36_3)
    lg00LowSv_36

theorem lg00LowCv_p37_0 :
    coverOk lg00Cert.cfgLow [0, 150] 0 [[0]] = true := by
  decide +kernel

end KAM.LG00Cert
