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
public import KAM.LG00Cert.Full.D22
public import KAM.LG00Cert.Full.D23
public import KAM.LG00Cert.Full.T931
public import KAM.LG00Cert.Full.T932
public import KAM.LG00Cert.Full.T933
public import KAM.LG00Cert.Full.T935
public import KAM.LG00Cert.Full.T936
public import KAM.LG00Cert.Kernel.PlanSplit
public import KAM.LG00Cert.Kernel.SegFast
public import KAM.LG00Cert.Kernel.WitMemo
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Full stage, module 937 (generated)

Pieces: Sv583 (decide), S583 (segment).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00FullSv_583 :
    partsSegOk lg00CkptFull lg00Jet.prog.ops lg00Cert.weight lg00Cert.cfgFull 583 5152 6213
      ![(chunksPart lg00Cert.weight 128 107 [lg00FullCh_p583_0_0, lg00FullCh_p583_0_1,
      lg00FullCh_p583_0_2, lg00FullCh_p583_0_3, lg00FullCh_p583_0_4, lg00FullCh_p583_0_5,
      lg00FullCh_p583_0_6, lg00FullCh_p583_0_7]), ([], 0), ([], 0), ([], 0)] = true := by
  decide +kernel

theorem lg00SegFull_583 :
    lg00CkptFull.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight
      lg00Cert.cfgFull lg00Cert.piEnc 583 = true :=
  segOk_of_partsSegOk (C := lg00CkptFull) (n := 2) (ops := lg00Jet.prog.ops)
    (K := lg00Cert.emb) (wit := lg00Cert.wit) (W := lg00Cert.weight)
    (cfg := lg00Cert.cfgFull) (pe := lg00Cert.piEnc) (j := 583)
    (a := 5152) (b := 6213) (len := 6232)
    (G := ![[[0], [1], [2]], [[0]], [[0]], [[0]]])
    (R := ![(chunksPart lg00Cert.weight 128 107 [lg00FullCh_p583_0_0, lg00FullCh_p583_0_1,
      lg00FullCh_p583_0_2, lg00FullCh_p583_0_3, lg00FullCh_p583_0_4, lg00FullCh_p583_0_5,
      lg00FullCh_p583_0_6, lg00FullCh_p583_0_7]), ([], 0), ([], 0), ([], 0)])
    (by decide +kernel)
    (forall_fin4 lg00FullCv_p583_0 lg00FullCv_p583_1 lg00FullCv_p583_2 lg00FullCv_p583_3)
    (forall_fin4 (AllP.mem (AllP.cons lg00FullPg_p583_0_0 (AllP.cons lg00FullPg_p583_0_1 (AllP.cons
      lg00FullPg_p583_0_2 AllP.nil)))) (AllP.mem (AllP.cons lg00FullPg_p583_1_0 AllP.nil))
      (AllP.mem (AllP.cons lg00FullPg_p583_2_0 AllP.nil)) (AllP.mem (AllP.cons lg00FullPg_p583_3_0
      AllP.nil)))
    (forall_fin4 lg00FullPrt_p583_0 lg00FullPrt_p583_1 lg00FullPrt_p583_2 lg00FullPrt_p583_3)
    lg00FullSv_583

end KAM.LG00Cert
