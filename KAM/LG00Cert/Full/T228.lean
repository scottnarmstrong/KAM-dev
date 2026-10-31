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
public import KAM.LG00Cert.Full.D4
public import KAM.LG00Cert.Full.T223
public import KAM.LG00Cert.Full.T224
public import KAM.LG00Cert.Full.T225
public import KAM.LG00Cert.Full.T226
public import KAM.LG00Cert.Full.T227
public import KAM.LG00Cert.Kernel.PlanSplit
public import KAM.LG00Cert.Kernel.SegFast
public import KAM.LG00Cert.Kernel.WitMemo
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Full stage, module 228 (generated)

Pieces: Sv74 (decide), S74 (segment).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00FullSv_74 :
    partsSegOk lg00CkptFull lg00Jet.prog.ops lg00Cert.weight lg00Cert.cfgFull 74 344 376 ![([], 0),
      ([], 0), (chunksPart lg00Cert.weight 128 93 [lg00FullCh_p74_2_0, lg00FullCh_p74_2_1,
      lg00FullCh_p74_2_2, lg00FullCh_p74_2_3, lg00FullCh_p74_2_4, lg00FullCh_p74_2_5]), ([], 0)] =
      true := by
  decide +kernel

theorem lg00SegFull_74 :
    lg00CkptFull.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight
      lg00Cert.cfgFull lg00Cert.piEnc 74 = true :=
  segOk_of_partsSegOk (C := lg00CkptFull) (n := 2) (ops := lg00Jet.prog.ops)
    (K := lg00Cert.emb) (wit := lg00Cert.wit) (W := lg00Cert.weight)
    (cfg := lg00Cert.cfgFull) (pe := lg00Cert.piEnc) (j := 74)
    (a := 344) (b := 376) (len := 381)
    (G := ![[[0]], [[0]], [[0], [1], [2]], [[0]]])
    (R := ![([], 0), ([], 0), (chunksPart lg00Cert.weight 128 93 [lg00FullCh_p74_2_0,
      lg00FullCh_p74_2_1, lg00FullCh_p74_2_2, lg00FullCh_p74_2_3, lg00FullCh_p74_2_4,
      lg00FullCh_p74_2_5]), ([], 0)])
    (by decide +kernel)
    (forall_fin4 lg00FullCv_p74_0 lg00FullCv_p74_1 lg00FullCv_p74_2 lg00FullCv_p74_3)
    (forall_fin4 (AllP.mem (AllP.cons lg00FullPg_p74_0_0 AllP.nil)) (AllP.mem (AllP.cons
      lg00FullPg_p74_1_0 AllP.nil)) (AllP.mem (AllP.cons lg00FullPg_p74_2_0 (AllP.cons
      lg00FullPg_p74_2_1 (AllP.cons lg00FullPg_p74_2_2 AllP.nil)))) (AllP.mem (AllP.cons
      lg00FullPg_p74_3_0 AllP.nil)))
    (forall_fin4 lg00FullPrt_p74_0 lg00FullPrt_p74_1 lg00FullPrt_p74_2 lg00FullPrt_p74_3)
    lg00FullSv_74

end KAM.LG00Cert
