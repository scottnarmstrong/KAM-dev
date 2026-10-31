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
public import KAM.LG00Cert.Full.T792
public import KAM.LG00Cert.Full.T793
public import KAM.LG00Cert.Full.T794
public import KAM.LG00Cert.Full.T796
public import KAM.LG00Cert.Kernel.PlanSplit
public import KAM.LG00Cert.Kernel.SegFast
public import KAM.LG00Cert.Kernel.WitMemo
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Full stage, module 797 (generated)

Pieces: Rp496_3 (part), Sv496 (decide), S496 (segment), Cvp497_0 (decide).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00FullPrt_p496_3 :
    realPart lg00Cert.weight lg00Cert.cfgFull [0, 5089]
      ((lg00CkptFull.slotPair lg00Cert.weight 4559).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 5074).1.poly)
      3 = some ([], 0) := by
  decide +kernel

theorem lg00FullSv_496 :
    partsSegOk lg00CkptFull lg00Jet.prog.ops lg00Cert.weight lg00Cert.cfgFull 496 4559 5074
      ![(chunksPart lg00Cert.weight 128 101 [lg00FullCh_p496_0_0, lg00FullCh_p496_0_1,
      lg00FullCh_p496_0_2, lg00FullCh_p496_0_3, lg00FullCh_p496_0_4, lg00FullCh_p496_0_5,
      lg00FullCh_p496_0_6]), ([], 0), ([], 0), ([], 0)] = true := by
  decide +kernel

theorem lg00SegFull_496 :
    lg00CkptFull.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight
      lg00Cert.cfgFull lg00Cert.piEnc 496 = true :=
  segOk_of_partsSegOk (C := lg00CkptFull) (n := 2) (ops := lg00Jet.prog.ops)
    (K := lg00Cert.emb) (wit := lg00Cert.wit) (W := lg00Cert.weight)
    (cfg := lg00Cert.cfgFull) (pe := lg00Cert.piEnc) (j := 496)
    (a := 4559) (b := 5074) (len := 5089)
    (G := ![[[0], [1], [2]], [[0]], [[0]], [[0]]])
    (R := ![(chunksPart lg00Cert.weight 128 101 [lg00FullCh_p496_0_0, lg00FullCh_p496_0_1,
      lg00FullCh_p496_0_2, lg00FullCh_p496_0_3, lg00FullCh_p496_0_4, lg00FullCh_p496_0_5,
      lg00FullCh_p496_0_6]), ([], 0), ([], 0), ([], 0)])
    (by decide +kernel)
    (forall_fin4 lg00FullCv_p496_0 lg00FullCv_p496_1 lg00FullCv_p496_2 lg00FullCv_p496_3)
    (forall_fin4 (AllP.mem (AllP.cons lg00FullPg_p496_0_0 (AllP.cons lg00FullPg_p496_0_1 (AllP.cons
      lg00FullPg_p496_0_2 AllP.nil)))) (AllP.mem (AllP.cons lg00FullPg_p496_1_0 AllP.nil))
      (AllP.mem (AllP.cons lg00FullPg_p496_2_0 AllP.nil)) (AllP.mem (AllP.cons lg00FullPg_p496_3_0
      AllP.nil)))
    (forall_fin4 lg00FullPrt_p496_0 lg00FullPrt_p496_1 lg00FullPrt_p496_2 lg00FullPrt_p496_3)
    lg00FullSv_496

theorem lg00FullCv_p497_0 :
    coverOk lg00Cert.cfgFull [0, 5090] 0 [[0]] = true := by
  decide +kernel

end KAM.LG00Cert
