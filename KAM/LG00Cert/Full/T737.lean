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
public import KAM.LG00Cert.Full.D19
public import KAM.LG00Cert.Full.T731
public import KAM.LG00Cert.Full.T732
public import KAM.LG00Cert.Full.T733
public import KAM.LG00Cert.Full.T735
public import KAM.LG00Cert.Full.T736
public import KAM.LG00Cert.Kernel.PlanSplit
public import KAM.LG00Cert.Kernel.SegFast
public import KAM.LG00Cert.Kernel.WitMemo
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Full stage, module 737 (generated)

Pieces: Sv456 (decide), S456 (segment).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00FullSv_456 :
    partsSegOk lg00CkptFull lg00Jet.prog.ops lg00Cert.weight lg00Cert.cfgFull 456 3677 4467
      ![(chunksPart lg00Cert.weight 128 108 [lg00FullCh_p456_0_0, lg00FullCh_p456_0_1,
      lg00FullCh_p456_0_2, lg00FullCh_p456_0_3, lg00FullCh_p456_0_4, lg00FullCh_p456_0_5,
      lg00FullCh_p456_0_6, lg00FullCh_p456_0_7]), ([], 0), ([], 0), ([], 0)] = true := by
  decide +kernel

theorem lg00SegFull_456 :
    lg00CkptFull.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight
      lg00Cert.cfgFull lg00Cert.piEnc 456 = true :=
  segOk_of_partsSegOk (C := lg00CkptFull) (n := 2) (ops := lg00Jet.prog.ops)
    (K := lg00Cert.emb) (wit := lg00Cert.wit) (W := lg00Cert.weight)
    (cfg := lg00Cert.cfgFull) (pe := lg00Cert.piEnc) (j := 456)
    (a := 3677) (b := 4467) (len := 4485)
    (G := ![[[0], [1], [2]], [[0]], [[0]], [[0]]])
    (R := ![(chunksPart lg00Cert.weight 128 108 [lg00FullCh_p456_0_0, lg00FullCh_p456_0_1,
      lg00FullCh_p456_0_2, lg00FullCh_p456_0_3, lg00FullCh_p456_0_4, lg00FullCh_p456_0_5,
      lg00FullCh_p456_0_6, lg00FullCh_p456_0_7]), ([], 0), ([], 0), ([], 0)])
    (by decide +kernel)
    (forall_fin4 lg00FullCv_p456_0 lg00FullCv_p456_1 lg00FullCv_p456_2 lg00FullCv_p456_3)
    (forall_fin4 (AllP.mem (AllP.cons lg00FullPg_p456_0_0 (AllP.cons lg00FullPg_p456_0_1 (AllP.cons
      lg00FullPg_p456_0_2 AllP.nil)))) (AllP.mem (AllP.cons lg00FullPg_p456_1_0 AllP.nil))
      (AllP.mem (AllP.cons lg00FullPg_p456_2_0 AllP.nil)) (AllP.mem (AllP.cons lg00FullPg_p456_3_0
      AllP.nil)))
    (forall_fin4 lg00FullPrt_p456_0 lg00FullPrt_p456_1 lg00FullPrt_p456_2 lg00FullPrt_p456_3)
    lg00FullSv_456

end KAM.LG00Cert
