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
public import KAM.LG00Cert.Full.D18
public import KAM.LG00Cert.Full.T713
public import KAM.LG00Cert.Full.T714
public import KAM.LG00Cert.Full.T715
public import KAM.LG00Cert.Full.T717
public import KAM.LG00Cert.Full.T718
public import KAM.LG00Cert.Kernel.PlanSplit
public import KAM.LG00Cert.Kernel.SegFast
public import KAM.LG00Cert.Kernel.WitMemo
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Full stage, module 719 (generated)

Pieces: Sv453 (decide), S453 (segment), Cvp454_0 (decide), Gp454_0_0 (group).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00FullSv_453 :
    partsSegOk lg00CkptFull lg00Jet.prog.ops lg00Cert.weight lg00Cert.cfgFull 453 3674 4467
      ![(chunksPart lg00Cert.weight 128 121 [lg00FullCh_p453_0_0, lg00FullCh_p453_0_1,
      lg00FullCh_p453_0_2, lg00FullCh_p453_0_3, lg00FullCh_p453_0_4, lg00FullCh_p453_0_5,
      lg00FullCh_p453_0_6, lg00FullCh_p453_0_7, lg00FullCh_p453_0_8, lg00FullCh_p453_0_9]), ([],
      0), ([], 0), ([], 0)] = true := by
  decide +kernel

theorem lg00SegFull_453 :
    lg00CkptFull.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight
      lg00Cert.cfgFull lg00Cert.piEnc 453 = true :=
  segOk_of_partsSegOk (C := lg00CkptFull) (n := 2) (ops := lg00Jet.prog.ops)
    (K := lg00Cert.emb) (wit := lg00Cert.wit) (W := lg00Cert.weight)
    (cfg := lg00Cert.cfgFull) (pe := lg00Cert.piEnc) (j := 453)
    (a := 3674) (b := 4467) (len := 4482)
    (G := ![[[0], [1], [2]], [[0]], [[0]], [[0]]])
    (R := ![(chunksPart lg00Cert.weight 128 121 [lg00FullCh_p453_0_0, lg00FullCh_p453_0_1,
      lg00FullCh_p453_0_2, lg00FullCh_p453_0_3, lg00FullCh_p453_0_4, lg00FullCh_p453_0_5,
      lg00FullCh_p453_0_6, lg00FullCh_p453_0_7, lg00FullCh_p453_0_8, lg00FullCh_p453_0_9]), ([],
      0), ([], 0), ([], 0)])
    (by decide +kernel)
    (forall_fin4 lg00FullCv_p453_0 lg00FullCv_p453_1 lg00FullCv_p453_2 lg00FullCv_p453_3)
    (forall_fin4 (AllP.mem (AllP.cons lg00FullPg_p453_0_0 (AllP.cons lg00FullPg_p453_0_1 (AllP.cons
      lg00FullPg_p453_0_2 AllP.nil)))) (AllP.mem (AllP.cons lg00FullPg_p453_1_0 AllP.nil))
      (AllP.mem (AllP.cons lg00FullPg_p453_2_0 AllP.nil)) (AllP.mem (AllP.cons lg00FullPg_p453_3_0
      AllP.nil)))
    (forall_fin4 lg00FullPrt_p453_0 lg00FullPrt_p453_1 lg00FullPrt_p453_2 lg00FullPrt_p453_3)
    lg00FullSv_453

theorem lg00FullCv_p454_0 :
    coverOk lg00Cert.cfgFull [0, 4483] 0 [[0]] = true := by
  decide +kernel

theorem lg00FullPg_p454_0_0 :
    groupOk lg00Cert.cfgFull [0, 4483]
      ((lg00CkptFull.slotPair lg00Cert.weight 3674).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 4468).1.poly)
      0 [0] = true := by
  decide +kernel

end KAM.LG00Cert
