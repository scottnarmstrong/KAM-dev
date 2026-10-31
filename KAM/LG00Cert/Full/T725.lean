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
public import KAM.LG00Cert.Full.D19
public import KAM.LG00Cert.Full.T719
public import KAM.LG00Cert.Full.T720
public import KAM.LG00Cert.Full.T721
public import KAM.LG00Cert.Full.T723
public import KAM.LG00Cert.Full.T724
public import KAM.LG00Cert.Kernel.PlanSplit
public import KAM.LG00Cert.Kernel.SegFast
public import KAM.LG00Cert.Kernel.WitMemo
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Full stage, module 725 (generated)

Pieces: Sv454 (decide), S454 (segment), Cvp455_0 (decide), Gp455_0_0 (group).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00FullSv_454 :
    partsSegOk lg00CkptFull lg00Jet.prog.ops lg00Cert.weight lg00Cert.cfgFull 454 3674 4468 ![([],
      0), ([], 0), (chunksPart lg00Cert.weight 128 121 [lg00FullCh_p454_2_0, lg00FullCh_p454_2_1,
      lg00FullCh_p454_2_2, lg00FullCh_p454_2_3, lg00FullCh_p454_2_4, lg00FullCh_p454_2_5,
      lg00FullCh_p454_2_6, lg00FullCh_p454_2_7, lg00FullCh_p454_2_8, lg00FullCh_p454_2_9]), ([],
      0)] = true := by
  decide +kernel

theorem lg00SegFull_454 :
    lg00CkptFull.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight
      lg00Cert.cfgFull lg00Cert.piEnc 454 = true :=
  segOk_of_partsSegOk (C := lg00CkptFull) (n := 2) (ops := lg00Jet.prog.ops)
    (K := lg00Cert.emb) (wit := lg00Cert.wit) (W := lg00Cert.weight)
    (cfg := lg00Cert.cfgFull) (pe := lg00Cert.piEnc) (j := 454)
    (a := 3674) (b := 4468) (len := 4483)
    (G := ![[[0]], [[0]], [[0], [1], [2]], [[0]]])
    (R := ![([], 0), ([], 0), (chunksPart lg00Cert.weight 128 121 [lg00FullCh_p454_2_0,
      lg00FullCh_p454_2_1, lg00FullCh_p454_2_2, lg00FullCh_p454_2_3, lg00FullCh_p454_2_4,
      lg00FullCh_p454_2_5, lg00FullCh_p454_2_6, lg00FullCh_p454_2_7, lg00FullCh_p454_2_8,
      lg00FullCh_p454_2_9]), ([], 0)])
    (by decide +kernel)
    (forall_fin4 lg00FullCv_p454_0 lg00FullCv_p454_1 lg00FullCv_p454_2 lg00FullCv_p454_3)
    (forall_fin4 (AllP.mem (AllP.cons lg00FullPg_p454_0_0 AllP.nil)) (AllP.mem (AllP.cons
      lg00FullPg_p454_1_0 AllP.nil)) (AllP.mem (AllP.cons lg00FullPg_p454_2_0 (AllP.cons
      lg00FullPg_p454_2_1 (AllP.cons lg00FullPg_p454_2_2 AllP.nil)))) (AllP.mem (AllP.cons
      lg00FullPg_p454_3_0 AllP.nil)))
    (forall_fin4 lg00FullPrt_p454_0 lg00FullPrt_p454_1 lg00FullPrt_p454_2 lg00FullPrt_p454_3)
    lg00FullSv_454

theorem lg00FullCv_p455_0 :
    coverOk lg00Cert.cfgFull [0, 4484] 0 [[0]] = true := by
  decide +kernel

theorem lg00FullPg_p455_0_0 :
    groupOk lg00Cert.cfgFull [0, 4484]
      ((lg00CkptFull.slotPair lg00Cert.weight 3674).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 4469).1.poly)
      0 [0] = true := by
  decide +kernel

end KAM.LG00Cert
