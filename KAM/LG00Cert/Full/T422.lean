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
public import KAM.LG00Cert.Full.Ckpt
public import KAM.LG00Cert.Full.D12
public import KAM.LG00Cert.Full.T416
public import KAM.LG00Cert.Full.T417
public import KAM.LG00Cert.Full.T418
public import KAM.LG00Cert.Full.T420
public import KAM.LG00Cert.Full.T421
public import KAM.LG00Cert.Kernel.PlanSplit
public import KAM.LG00Cert.Kernel.SegFast
public import KAM.LG00Cert.Kernel.WitMemo
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Full stage, module 422 (generated)

Pieces: Sv280 (decide), S280 (segment), Cvp281_0 (decide).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00FullSv_280 :
    partsSegOk lg00CkptFull lg00Jet.prog.ops lg00Cert.weight lg00Cert.cfgFull 280 1778 2413
      ![(chunksPart lg00Cert.weight 128 113 [lg00FullCh_p280_0_0, lg00FullCh_p280_0_1,
      lg00FullCh_p280_0_2, lg00FullCh_p280_0_3, lg00FullCh_p280_0_4, lg00FullCh_p280_0_5,
      lg00FullCh_p280_0_6, lg00FullCh_p280_0_7, lg00FullCh_p280_0_8]), ([], 0), ([], 0), ([], 0)] =
      true := by
  decide +kernel

theorem lg00SegFull_280 :
    lg00CkptFull.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight
      lg00Cert.cfgFull lg00Cert.piEnc 280 = true :=
  segOk_of_partsSegOk (C := lg00CkptFull) (n := 2) (ops := lg00Jet.prog.ops)
    (K := lg00Cert.emb) (wit := lg00Cert.wit) (W := lg00Cert.weight)
    (cfg := lg00Cert.cfgFull) (pe := lg00Cert.piEnc) (j := 280)
    (a := 1778) (b := 2413) (len := 2431)
    (G := ![[[0], [1], [2]], [[0]], [[0]], [[0]]])
    (R := ![(chunksPart lg00Cert.weight 128 113 [lg00FullCh_p280_0_0, lg00FullCh_p280_0_1,
      lg00FullCh_p280_0_2, lg00FullCh_p280_0_3, lg00FullCh_p280_0_4, lg00FullCh_p280_0_5,
      lg00FullCh_p280_0_6, lg00FullCh_p280_0_7, lg00FullCh_p280_0_8]), ([], 0), ([], 0), ([], 0)])
    (by decide +kernel)
    (forall_fin4 lg00FullCv_p280_0 lg00FullCv_p280_1 lg00FullCv_p280_2 lg00FullCv_p280_3)
    (forall_fin4 (AllP.mem (AllP.cons lg00FullPg_p280_0_0 (AllP.cons lg00FullPg_p280_0_1 (AllP.cons
      lg00FullPg_p280_0_2 AllP.nil)))) (AllP.mem (AllP.cons lg00FullPg_p280_1_0 AllP.nil))
      (AllP.mem (AllP.cons lg00FullPg_p280_2_0 AllP.nil)) (AllP.mem (AllP.cons lg00FullPg_p280_3_0
      AllP.nil)))
    (forall_fin4 lg00FullPrt_p280_0 lg00FullPrt_p280_1 lg00FullPrt_p280_2 lg00FullPrt_p280_3)
    lg00FullSv_280

theorem lg00FullCv_p281_0 :
    coverOk lg00Cert.cfgFull [0, 2432] 0 [[0], [1], [2]] = true := by
  decide +kernel

end KAM.LG00Cert
