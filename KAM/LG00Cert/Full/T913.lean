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
public import KAM.LG00Cert.Full.D21
public import KAM.LG00Cert.Full.D22
public import KAM.LG00Cert.Full.T907
public import KAM.LG00Cert.Full.T908
public import KAM.LG00Cert.Full.T909
public import KAM.LG00Cert.Full.T911
public import KAM.LG00Cert.Full.T912
public import KAM.LG00Cert.Kernel.PlanSplit
public import KAM.LG00Cert.Kernel.SegFast
public import KAM.LG00Cert.Kernel.WitMemo
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Full stage, module 913 (generated)

Pieces: Sv579 (decide), S579 (segment), Cvp580_0 (decide), Gp580_0_0 (group).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00FullSv_579 :
    partsSegOk lg00CkptFull lg00Jet.prog.ops lg00Cert.weight lg00Cert.cfgFull 579 5150 6213
      ![(chunksPart lg00Cert.weight 128 118 [lg00FullCh_p579_0_0, lg00FullCh_p579_0_1,
      lg00FullCh_p579_0_2, lg00FullCh_p579_0_3, lg00FullCh_p579_0_4, lg00FullCh_p579_0_5,
      lg00FullCh_p579_0_6, lg00FullCh_p579_0_7, lg00FullCh_p579_0_8, lg00FullCh_p579_0_9]), ([],
      0), ([], 0), ([], 0)] = true := by
  decide +kernel

theorem lg00SegFull_579 :
    lg00CkptFull.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight
      lg00Cert.cfgFull lg00Cert.piEnc 579 = true :=
  segOk_of_partsSegOk (C := lg00CkptFull) (n := 2) (ops := lg00Jet.prog.ops)
    (K := lg00Cert.emb) (wit := lg00Cert.wit) (W := lg00Cert.weight)
    (cfg := lg00Cert.cfgFull) (pe := lg00Cert.piEnc) (j := 579)
    (a := 5150) (b := 6213) (len := 6228)
    (G := ![[[0], [1], [2]], [[0]], [[0]], [[0]]])
    (R := ![(chunksPart lg00Cert.weight 128 118 [lg00FullCh_p579_0_0, lg00FullCh_p579_0_1,
      lg00FullCh_p579_0_2, lg00FullCh_p579_0_3, lg00FullCh_p579_0_4, lg00FullCh_p579_0_5,
      lg00FullCh_p579_0_6, lg00FullCh_p579_0_7, lg00FullCh_p579_0_8, lg00FullCh_p579_0_9]), ([],
      0), ([], 0), ([], 0)])
    (by decide +kernel)
    (forall_fin4 lg00FullCv_p579_0 lg00FullCv_p579_1 lg00FullCv_p579_2 lg00FullCv_p579_3)
    (forall_fin4 (AllP.mem (AllP.cons lg00FullPg_p579_0_0 (AllP.cons lg00FullPg_p579_0_1 (AllP.cons
      lg00FullPg_p579_0_2 AllP.nil)))) (AllP.mem (AllP.cons lg00FullPg_p579_1_0 AllP.nil))
      (AllP.mem (AllP.cons lg00FullPg_p579_2_0 AllP.nil)) (AllP.mem (AllP.cons lg00FullPg_p579_3_0
      AllP.nil)))
    (forall_fin4 lg00FullPrt_p579_0 lg00FullPrt_p579_1 lg00FullPrt_p579_2 lg00FullPrt_p579_3)
    lg00FullSv_579

theorem lg00FullCv_p580_0 :
    coverOk lg00Cert.cfgFull [0, 6229] 0 [[0]] = true := by
  decide +kernel

theorem lg00FullPg_p580_0_0 :
    groupOk lg00Cert.cfgFull [0, 6229]
      ((lg00CkptFull.slotPair lg00Cert.weight 5150).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 6214).1.poly)
      0 [0] = true := by
  decide +kernel

end KAM.LG00Cert
