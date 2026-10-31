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
public import KAM.LG00Cert.Full.D4
public import KAM.LG00Cert.Full.T218
public import KAM.LG00Cert.Full.T219
public import KAM.LG00Cert.Full.T220
public import KAM.LG00Cert.Full.T221
public import KAM.LG00Cert.Full.T222
public import KAM.LG00Cert.Kernel.PlanSplit
public import KAM.LG00Cert.Kernel.SegFast
public import KAM.LG00Cert.Kernel.WitMemo
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Full stage, module 223 (generated)

Pieces: Sv73 (decide), S73 (segment), Cvp74_0 (decide), Gp74_0_0 (group).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00FullSv_73 :
    partsSegOk lg00CkptFull lg00Jet.prog.ops lg00Cert.weight lg00Cert.cfgFull 73 344 379
      ![(chunksPart lg00Cert.weight 128 92 [lg00FullCh_p73_0_0, lg00FullCh_p73_0_1,
      lg00FullCh_p73_0_2, lg00FullCh_p73_0_3, lg00FullCh_p73_0_4, lg00FullCh_p73_0_5]), ([], 0),
      ([], 0), ([], 0)] = true := by
  decide +kernel

theorem lg00SegFull_73 :
    lg00CkptFull.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight
      lg00Cert.cfgFull lg00Cert.piEnc 73 = true :=
  segOk_of_partsSegOk (C := lg00CkptFull) (n := 2) (ops := lg00Jet.prog.ops)
    (K := lg00Cert.emb) (wit := lg00Cert.wit) (W := lg00Cert.weight)
    (cfg := lg00Cert.cfgFull) (pe := lg00Cert.piEnc) (j := 73)
    (a := 344) (b := 379) (len := 380)
    (G := ![[[0], [1], [2]], [[0]], [[0]], [[0]]])
    (R := ![(chunksPart lg00Cert.weight 128 92 [lg00FullCh_p73_0_0, lg00FullCh_p73_0_1,
      lg00FullCh_p73_0_2, lg00FullCh_p73_0_3, lg00FullCh_p73_0_4, lg00FullCh_p73_0_5]), ([], 0),
      ([], 0), ([], 0)])
    (by decide +kernel)
    (forall_fin4 lg00FullCv_p73_0 lg00FullCv_p73_1 lg00FullCv_p73_2 lg00FullCv_p73_3)
    (forall_fin4 (AllP.mem (AllP.cons lg00FullPg_p73_0_0 (AllP.cons lg00FullPg_p73_0_1 (AllP.cons
      lg00FullPg_p73_0_2 AllP.nil)))) (AllP.mem (AllP.cons lg00FullPg_p73_1_0 AllP.nil)) (AllP.mem
      (AllP.cons lg00FullPg_p73_2_0 AllP.nil)) (AllP.mem (AllP.cons lg00FullPg_p73_3_0 AllP.nil)))
    (forall_fin4 lg00FullPrt_p73_0 lg00FullPrt_p73_1 lg00FullPrt_p73_2 lg00FullPrt_p73_3)
    lg00FullSv_73

theorem lg00FullCv_p74_0 :
    coverOk lg00Cert.cfgFull [0, 381] 0 [[0]] = true := by
  decide +kernel

theorem lg00FullPg_p74_0_0 :
    groupOk lg00Cert.cfgFull [0, 381]
      ((lg00CkptFull.slotPair lg00Cert.weight 344).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 376).1.poly)
      0 [0] = true := by
  decide +kernel

end KAM.LG00Cert
