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
public import KAM.LG00Cert.Full.D1
public import KAM.LG00Cert.Full.T40
public import KAM.LG00Cert.Full.T41
public import KAM.LG00Cert.Full.T42
public import KAM.LG00Cert.Full.T44
public import KAM.LG00Cert.Full.T45
public import KAM.LG00Cert.Kernel.PlanSplit
public import KAM.LG00Cert.Kernel.SegFast
public import KAM.LG00Cert.Kernel.WitMemo
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Full stage, module 46 (generated)

Pieces: Sv28 (decide), S28 (segment), Cvp29_0 (decide), Gp29_0_0 (group).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00FullSv_28 :
    partsSegOk lg00CkptFull lg00Jet.prog.ops lg00Cert.weight lg00Cert.cfgFull 28 66 141
      ![(chunksPart lg00Cert.weight 128 119 [lg00FullCh_p28_0_0, lg00FullCh_p28_0_1,
      lg00FullCh_p28_0_2, lg00FullCh_p28_0_3, lg00FullCh_p28_0_4, lg00FullCh_p28_0_5,
      lg00FullCh_p28_0_6, lg00FullCh_p28_0_7, lg00FullCh_p28_0_8, lg00FullCh_p28_0_9]), ([], 0),
      ([], 0), ([], 0)] = true := by
  decide +kernel

theorem lg00SegFull_28 :
    lg00CkptFull.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight
      lg00Cert.cfgFull lg00Cert.piEnc 28 = true :=
  segOk_of_partsSegOk (C := lg00CkptFull) (n := 2) (ops := lg00Jet.prog.ops)
    (K := lg00Cert.emb) (wit := lg00Cert.wit) (W := lg00Cert.weight)
    (cfg := lg00Cert.cfgFull) (pe := lg00Cert.piEnc) (j := 28)
    (a := 66) (b := 141) (len := 145)
    (G := ![[[0], [1], [2]], [[0]], [[0]], [[0]]])
    (R := ![(chunksPart lg00Cert.weight 128 119 [lg00FullCh_p28_0_0, lg00FullCh_p28_0_1,
      lg00FullCh_p28_0_2, lg00FullCh_p28_0_3, lg00FullCh_p28_0_4, lg00FullCh_p28_0_5,
      lg00FullCh_p28_0_6, lg00FullCh_p28_0_7, lg00FullCh_p28_0_8, lg00FullCh_p28_0_9]), ([], 0),
      ([], 0), ([], 0)])
    (by decide +kernel)
    (forall_fin4 lg00FullCv_p28_0 lg00FullCv_p28_1 lg00FullCv_p28_2 lg00FullCv_p28_3)
    (forall_fin4 (AllP.mem (AllP.cons lg00FullPg_p28_0_0 (AllP.cons lg00FullPg_p28_0_1 (AllP.cons
      lg00FullPg_p28_0_2 AllP.nil)))) (AllP.mem (AllP.cons lg00FullPg_p28_1_0 AllP.nil)) (AllP.mem
      (AllP.cons lg00FullPg_p28_2_0 AllP.nil)) (AllP.mem (AllP.cons lg00FullPg_p28_3_0 AllP.nil)))
    (forall_fin4 lg00FullPrt_p28_0 lg00FullPrt_p28_1 lg00FullPrt_p28_2 lg00FullPrt_p28_3)
    lg00FullSv_28

theorem lg00FullCv_p29_0 :
    coverOk lg00Cert.cfgFull [0, 146] 0 [[0]] = true := by
  decide +kernel

theorem lg00FullPg_p29_0_0 :
    groupOk lg00Cert.cfgFull [0, 146]
      ((lg00CkptFull.slotPair lg00Cert.weight 66).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 142).1.poly)
      0 [0] = true := by
  decide +kernel

end KAM.LG00Cert
