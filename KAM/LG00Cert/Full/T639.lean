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
public import KAM.LG00Cert.Full.D17
public import KAM.LG00Cert.Full.T635
public import KAM.LG00Cert.Full.T636
public import KAM.LG00Cert.Full.T637
public import KAM.LG00Cert.Full.T638
public import KAM.LG00Cert.Kernel.PlanSplit
public import KAM.LG00Cert.Kernel.SegFast
public import KAM.LG00Cert.Kernel.WitMemo
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Full stage, module 639 (generated)

Pieces: Sv393 (decide), S393 (segment).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00FullSv_393 :
    partsSegOk lg00CkptFull lg00Jet.prog.ops lg00Cert.weight lg00Cert.cfgFull 393 3672 3670
      ![(chunksPart lg00Cert.weight 128 90 [lg00FullCh_p393_0_0, lg00FullCh_p393_0_1,
      lg00FullCh_p393_0_2, lg00FullCh_p393_0_3, lg00FullCh_p393_0_4, lg00FullCh_p393_0_5]), ([],
      0), ([], 0), ([], 0)] = true := by
  decide +kernel

theorem lg00SegFull_393 :
    lg00CkptFull.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight
      lg00Cert.cfgFull lg00Cert.piEnc 393 = true :=
  segOk_of_partsSegOk (C := lg00CkptFull) (n := 2) (ops := lg00Jet.prog.ops)
    (K := lg00Cert.emb) (wit := lg00Cert.wit) (W := lg00Cert.weight)
    (cfg := lg00Cert.cfgFull) (pe := lg00Cert.piEnc) (j := 393)
    (a := 3672) (b := 3670) (len := 3674)
    (G := ![[[0], [1], [2]], [[0]], [[0]], [[0]]])
    (R := ![(chunksPart lg00Cert.weight 128 90 [lg00FullCh_p393_0_0, lg00FullCh_p393_0_1,
      lg00FullCh_p393_0_2, lg00FullCh_p393_0_3, lg00FullCh_p393_0_4, lg00FullCh_p393_0_5]), ([],
      0), ([], 0), ([], 0)])
    (by decide +kernel)
    (forall_fin4 lg00FullCv_p393_0 lg00FullCv_p393_1 lg00FullCv_p393_2 lg00FullCv_p393_3)
    (forall_fin4 (AllP.mem (AllP.cons lg00FullPg_p393_0_0 (AllP.cons lg00FullPg_p393_0_1 (AllP.cons
      lg00FullPg_p393_0_2 AllP.nil)))) (AllP.mem (AllP.cons lg00FullPg_p393_1_0 AllP.nil))
      (AllP.mem (AllP.cons lg00FullPg_p393_2_0 AllP.nil)) (AllP.mem (AllP.cons lg00FullPg_p393_3_0
      AllP.nil)))
    (forall_fin4 lg00FullPrt_p393_0 lg00FullPrt_p393_1 lg00FullPrt_p393_2 lg00FullPrt_p393_3)
    lg00FullSv_393

end KAM.LG00Cert
