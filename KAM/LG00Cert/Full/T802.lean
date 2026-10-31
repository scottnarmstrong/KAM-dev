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
public import KAM.LG00Cert.Full.D20
public import KAM.LG00Cert.Full.T797
public import KAM.LG00Cert.Full.T798
public import KAM.LG00Cert.Full.T799
public import KAM.LG00Cert.Full.T801
public import KAM.LG00Cert.Kernel.PlanSplit
public import KAM.LG00Cert.Kernel.SegFast
public import KAM.LG00Cert.Kernel.WitMemo
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Full stage, module 802 (generated)

Pieces: Sv497 (decide), S497 (segment), Cvp498_0 (decide), Gp498_0_0 (group).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00FullSv_497 :
    partsSegOk lg00CkptFull lg00Jet.prog.ops lg00Cert.weight lg00Cert.cfgFull 497 4559 5075 ![([],
      0), ([], 0), (chunksPart lg00Cert.weight 128 101 [lg00FullCh_p497_2_0, lg00FullCh_p497_2_1,
      lg00FullCh_p497_2_2, lg00FullCh_p497_2_3, lg00FullCh_p497_2_4, lg00FullCh_p497_2_5,
      lg00FullCh_p497_2_6]), ([], 0)] = true := by
  decide +kernel

theorem lg00SegFull_497 :
    lg00CkptFull.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight
      lg00Cert.cfgFull lg00Cert.piEnc 497 = true :=
  segOk_of_partsSegOk (C := lg00CkptFull) (n := 2) (ops := lg00Jet.prog.ops)
    (K := lg00Cert.emb) (wit := lg00Cert.wit) (W := lg00Cert.weight)
    (cfg := lg00Cert.cfgFull) (pe := lg00Cert.piEnc) (j := 497)
    (a := 4559) (b := 5075) (len := 5090)
    (G := ![[[0]], [[0]], [[0], [1], [2]], [[0]]])
    (R := ![([], 0), ([], 0), (chunksPart lg00Cert.weight 128 101 [lg00FullCh_p497_2_0,
      lg00FullCh_p497_2_1, lg00FullCh_p497_2_2, lg00FullCh_p497_2_3, lg00FullCh_p497_2_4,
      lg00FullCh_p497_2_5, lg00FullCh_p497_2_6]), ([], 0)])
    (by decide +kernel)
    (forall_fin4 lg00FullCv_p497_0 lg00FullCv_p497_1 lg00FullCv_p497_2 lg00FullCv_p497_3)
    (forall_fin4 (AllP.mem (AllP.cons lg00FullPg_p497_0_0 AllP.nil)) (AllP.mem (AllP.cons
      lg00FullPg_p497_1_0 AllP.nil)) (AllP.mem (AllP.cons lg00FullPg_p497_2_0 (AllP.cons
      lg00FullPg_p497_2_1 (AllP.cons lg00FullPg_p497_2_2 AllP.nil)))) (AllP.mem (AllP.cons
      lg00FullPg_p497_3_0 AllP.nil)))
    (forall_fin4 lg00FullPrt_p497_0 lg00FullPrt_p497_1 lg00FullPrt_p497_2 lg00FullPrt_p497_3)
    lg00FullSv_497

theorem lg00FullCv_p498_0 :
    coverOk lg00Cert.cfgFull [0, 5091] 0 [[0]] = true := by
  decide +kernel

theorem lg00FullPg_p498_0_0 :
    groupOk lg00Cert.cfgFull [0, 5091]
      ((lg00CkptFull.slotPair lg00Cert.weight 4559).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 5076).1.poly)
      0 [0] = true := by
  decide +kernel

end KAM.LG00Cert
