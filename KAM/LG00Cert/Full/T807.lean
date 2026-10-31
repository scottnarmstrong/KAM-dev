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
public import KAM.LG00Cert.Full.T802
public import KAM.LG00Cert.Full.T803
public import KAM.LG00Cert.Full.T804
public import KAM.LG00Cert.Full.T806
public import KAM.LG00Cert.Kernel.PlanSplit
public import KAM.LG00Cert.Kernel.SegFast
public import KAM.LG00Cert.Kernel.WitMemo
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Full stage, module 807 (generated)

Pieces: Sv498 (decide), S498 (segment).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00FullSv_498 :
    partsSegOk lg00CkptFull lg00Jet.prog.ops lg00Cert.weight lg00Cert.cfgFull 498 4559 5076 ![([],
      0), ([], 0), (chunksPart lg00Cert.weight 128 101 [lg00FullCh_p498_2_0, lg00FullCh_p498_2_1,
      lg00FullCh_p498_2_2, lg00FullCh_p498_2_3, lg00FullCh_p498_2_4, lg00FullCh_p498_2_5,
      lg00FullCh_p498_2_6]), ([], 0)] = true := by
  decide +kernel

theorem lg00SegFull_498 :
    lg00CkptFull.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight
      lg00Cert.cfgFull lg00Cert.piEnc 498 = true :=
  segOk_of_partsSegOk (C := lg00CkptFull) (n := 2) (ops := lg00Jet.prog.ops)
    (K := lg00Cert.emb) (wit := lg00Cert.wit) (W := lg00Cert.weight)
    (cfg := lg00Cert.cfgFull) (pe := lg00Cert.piEnc) (j := 498)
    (a := 4559) (b := 5076) (len := 5091)
    (G := ![[[0]], [[0]], [[0], [1], [2]], [[0]]])
    (R := ![([], 0), ([], 0), (chunksPart lg00Cert.weight 128 101 [lg00FullCh_p498_2_0,
      lg00FullCh_p498_2_1, lg00FullCh_p498_2_2, lg00FullCh_p498_2_3, lg00FullCh_p498_2_4,
      lg00FullCh_p498_2_5, lg00FullCh_p498_2_6]), ([], 0)])
    (by decide +kernel)
    (forall_fin4 lg00FullCv_p498_0 lg00FullCv_p498_1 lg00FullCv_p498_2 lg00FullCv_p498_3)
    (forall_fin4 (AllP.mem (AllP.cons lg00FullPg_p498_0_0 AllP.nil)) (AllP.mem (AllP.cons
      lg00FullPg_p498_1_0 AllP.nil)) (AllP.mem (AllP.cons lg00FullPg_p498_2_0 (AllP.cons
      lg00FullPg_p498_2_1 (AllP.cons lg00FullPg_p498_2_2 AllP.nil)))) (AllP.mem (AllP.cons
      lg00FullPg_p498_3_0 AllP.nil)))
    (forall_fin4 lg00FullPrt_p498_0 lg00FullPrt_p498_1 lg00FullPrt_p498_2 lg00FullPrt_p498_3)
    lg00FullSv_498

end KAM.LG00Cert
