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
public import KAM.LG00Cert.Full.D13
public import KAM.LG00Cert.Full.T469
public import KAM.LG00Cert.Full.T470
public import KAM.LG00Cert.Full.T471
public import KAM.LG00Cert.Full.T473
public import KAM.LG00Cert.Full.T474
public import KAM.LG00Cert.Kernel.PlanSplit
public import KAM.LG00Cert.Kernel.SegFast
public import KAM.LG00Cert.Kernel.WitMemo
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Full stage, module 475 (generated)

Pieces: Sv309 (decide), S309 (segment), Cvp310_0 (decide), Gp310_0_0 (group).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00FullSv_309 :
    partsSegOk lg00CkptFull lg00Jet.prog.ops lg00Cert.weight lg00Cert.cfgFull 309 2585 2704
      ![(chunksPart lg00Cert.weight 128 106 [lg00FullCh_p309_0_0, lg00FullCh_p309_0_1,
      lg00FullCh_p309_0_2, lg00FullCh_p309_0_3, lg00FullCh_p309_0_4, lg00FullCh_p309_0_5,
      lg00FullCh_p309_0_6, lg00FullCh_p309_0_7]), ([], 0), ([], 0), ([], 0)] = true := by
  decide +kernel

theorem lg00SegFull_309 :
    lg00CkptFull.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight
      lg00Cert.cfgFull lg00Cert.piEnc 309 = true :=
  segOk_of_partsSegOk (C := lg00CkptFull) (n := 2) (ops := lg00Jet.prog.ops)
    (K := lg00Cert.emb) (wit := lg00Cert.wit) (W := lg00Cert.weight)
    (cfg := lg00Cert.cfgFull) (pe := lg00Cert.piEnc) (j := 309)
    (a := 2585) (b := 2704) (len := 2708)
    (G := ![[[0], [1], [2]], [[0]], [[0]], [[0]]])
    (R := ![(chunksPart lg00Cert.weight 128 106 [lg00FullCh_p309_0_0, lg00FullCh_p309_0_1,
      lg00FullCh_p309_0_2, lg00FullCh_p309_0_3, lg00FullCh_p309_0_4, lg00FullCh_p309_0_5,
      lg00FullCh_p309_0_6, lg00FullCh_p309_0_7]), ([], 0), ([], 0), ([], 0)])
    (by decide +kernel)
    (forall_fin4 lg00FullCv_p309_0 lg00FullCv_p309_1 lg00FullCv_p309_2 lg00FullCv_p309_3)
    (forall_fin4 (AllP.mem (AllP.cons lg00FullPg_p309_0_0 (AllP.cons lg00FullPg_p309_0_1 (AllP.cons
      lg00FullPg_p309_0_2 AllP.nil)))) (AllP.mem (AllP.cons lg00FullPg_p309_1_0 AllP.nil))
      (AllP.mem (AllP.cons lg00FullPg_p309_2_0 AllP.nil)) (AllP.mem (AllP.cons lg00FullPg_p309_3_0
      AllP.nil)))
    (forall_fin4 lg00FullPrt_p309_0 lg00FullPrt_p309_1 lg00FullPrt_p309_2 lg00FullPrt_p309_3)
    lg00FullSv_309

theorem lg00FullCv_p310_0 :
    coverOk lg00Cert.cfgFull [0, 2709] 0 [[0]] = true := by
  decide +kernel

theorem lg00FullPg_p310_0_0 :
    groupOk lg00Cert.cfgFull [0, 2709]
      ((lg00CkptFull.slotPair lg00Cert.weight 2585).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 2705).1.poly)
      0 [0] = true := by
  decide +kernel

end KAM.LG00Cert
