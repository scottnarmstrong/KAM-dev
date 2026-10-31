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
public import KAM.LG00Cert.Full.D15
public import KAM.LG00Cert.Full.T518
public import KAM.LG00Cert.Full.T519
public import KAM.LG00Cert.Full.T520
public import KAM.LG00Cert.Full.T521
public import KAM.LG00Cert.Full.T522
public import KAM.LG00Cert.Kernel.PlanSplit
public import KAM.LG00Cert.Kernel.SegFast
public import KAM.LG00Cert.Kernel.WitMemo
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Full stage, module 523 (generated)

Pieces: Sv324 (decide), S324 (segment).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00FullSv_324 :
    partsSegOk lg00CkptFull lg00Jet.prog.ops lg00Cert.weight lg00Cert.cfgFull 324 2745 2779
      ![(chunksPart lg00Cert.weight 128 94 [lg00FullCh_p324_0_0, lg00FullCh_p324_0_1,
      lg00FullCh_p324_0_2, lg00FullCh_p324_0_3, lg00FullCh_p324_0_4, lg00FullCh_p324_0_5]), ([],
      0), ([], 0), ([], 0)] = true := by
  decide +kernel

theorem lg00SegFull_324 :
    lg00CkptFull.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight
      lg00Cert.cfgFull lg00Cert.piEnc 324 = true :=
  segOk_of_partsSegOk (C := lg00CkptFull) (n := 2) (ops := lg00Jet.prog.ops)
    (K := lg00Cert.emb) (wit := lg00Cert.wit) (W := lg00Cert.weight)
    (cfg := lg00Cert.cfgFull) (pe := lg00Cert.piEnc) (j := 324)
    (a := 2745) (b := 2779) (len := 2794)
    (G := ![[[0], [1], [2]], [[0]], [[0]], [[0]]])
    (R := ![(chunksPart lg00Cert.weight 128 94 [lg00FullCh_p324_0_0, lg00FullCh_p324_0_1,
      lg00FullCh_p324_0_2, lg00FullCh_p324_0_3, lg00FullCh_p324_0_4, lg00FullCh_p324_0_5]), ([],
      0), ([], 0), ([], 0)])
    (by decide +kernel)
    (forall_fin4 lg00FullCv_p324_0 lg00FullCv_p324_1 lg00FullCv_p324_2 lg00FullCv_p324_3)
    (forall_fin4 (AllP.mem (AllP.cons lg00FullPg_p324_0_0 (AllP.cons lg00FullPg_p324_0_1 (AllP.cons
      lg00FullPg_p324_0_2 AllP.nil)))) (AllP.mem (AllP.cons lg00FullPg_p324_1_0 AllP.nil))
      (AllP.mem (AllP.cons lg00FullPg_p324_2_0 AllP.nil)) (AllP.mem (AllP.cons lg00FullPg_p324_3_0
      AllP.nil)))
    (forall_fin4 lg00FullPrt_p324_0 lg00FullPrt_p324_1 lg00FullPrt_p324_2 lg00FullPrt_p324_3)
    lg00FullSv_324

end KAM.LG00Cert
