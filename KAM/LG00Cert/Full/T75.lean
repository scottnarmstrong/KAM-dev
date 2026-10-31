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
public import KAM.LG00Cert.Full.D2
public import KAM.LG00Cert.Full.T70
public import KAM.LG00Cert.Full.T71
public import KAM.LG00Cert.Full.T72
public import KAM.LG00Cert.Full.T73
public import KAM.LG00Cert.Full.T74
public import KAM.LG00Cert.Kernel.PlanSplit
public import KAM.LG00Cert.Kernel.SegFast
public import KAM.LG00Cert.Kernel.WitMemo
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Full stage, module 75 (generated)

Pieces: Sv38 (decide), S38 (segment).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00FullSv_38 :
    partsSegOk lg00CkptFull lg00Jet.prog.ops lg00Cert.weight lg00Cert.cfgFull 38 182 175
      ![(chunksPart lg00Cert.weight 128 90 [lg00FullCh_p38_0_0, lg00FullCh_p38_0_1,
      lg00FullCh_p38_0_2, lg00FullCh_p38_0_3, lg00FullCh_p38_0_4, lg00FullCh_p38_0_5]), ([], 0),
      ([], 0), ([], 0)] = true := by
  decide +kernel

theorem lg00SegFull_38 :
    lg00CkptFull.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight
      lg00Cert.cfgFull lg00Cert.piEnc 38 = true :=
  segOk_of_partsSegOk (C := lg00CkptFull) (n := 2) (ops := lg00Jet.prog.ops)
    (K := lg00Cert.emb) (wit := lg00Cert.wit) (W := lg00Cert.weight)
    (cfg := lg00Cert.cfgFull) (pe := lg00Cert.piEnc) (j := 38)
    (a := 182) (b := 175) (len := 187)
    (G := ![[[0], [1], [2]], [[0]], [[0]], [[0]]])
    (R := ![(chunksPart lg00Cert.weight 128 90 [lg00FullCh_p38_0_0, lg00FullCh_p38_0_1,
      lg00FullCh_p38_0_2, lg00FullCh_p38_0_3, lg00FullCh_p38_0_4, lg00FullCh_p38_0_5]), ([], 0),
      ([], 0), ([], 0)])
    (by decide +kernel)
    (forall_fin4 lg00FullCv_p38_0 lg00FullCv_p38_1 lg00FullCv_p38_2 lg00FullCv_p38_3)
    (forall_fin4 (AllP.mem (AllP.cons lg00FullPg_p38_0_0 (AllP.cons lg00FullPg_p38_0_1 (AllP.cons
      lg00FullPg_p38_0_2 AllP.nil)))) (AllP.mem (AllP.cons lg00FullPg_p38_1_0 AllP.nil)) (AllP.mem
      (AllP.cons lg00FullPg_p38_2_0 AllP.nil)) (AllP.mem (AllP.cons lg00FullPg_p38_3_0 AllP.nil)))
    (forall_fin4 lg00FullPrt_p38_0 lg00FullPrt_p38_1 lg00FullPrt_p38_2 lg00FullPrt_p38_3)
    lg00FullSv_38

end KAM.LG00Cert
