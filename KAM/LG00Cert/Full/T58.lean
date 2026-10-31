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
public import KAM.LG00Cert.Full.D2
public import KAM.LG00Cert.Full.T52
public import KAM.LG00Cert.Full.T53
public import KAM.LG00Cert.Full.T54
public import KAM.LG00Cert.Full.T56
public import KAM.LG00Cert.Full.T57
public import KAM.LG00Cert.Kernel.PlanSplit
public import KAM.LG00Cert.Kernel.SegFast
public import KAM.LG00Cert.Kernel.WitMemo
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Full stage, module 58 (generated)

Pieces: Sv30 (decide), S30 (segment).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00FullSv_30 :
    partsSegOk lg00CkptFull lg00Jet.prog.ops lg00Cert.weight lg00Cert.cfgFull 30 69 141
      ![(chunksPart lg00Cert.weight 128 106 [lg00FullCh_p30_0_0, lg00FullCh_p30_0_1,
      lg00FullCh_p30_0_2, lg00FullCh_p30_0_3, lg00FullCh_p30_0_4, lg00FullCh_p30_0_5,
      lg00FullCh_p30_0_6, lg00FullCh_p30_0_7]), ([], 0), ([], 0), ([], 0)] = true := by
  decide +kernel

theorem lg00SegFull_30 :
    lg00CkptFull.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight
      lg00Cert.cfgFull lg00Cert.piEnc 30 = true :=
  segOk_of_partsSegOk (C := lg00CkptFull) (n := 2) (ops := lg00Jet.prog.ops)
    (K := lg00Cert.emb) (wit := lg00Cert.wit) (W := lg00Cert.weight)
    (cfg := lg00Cert.cfgFull) (pe := lg00Cert.piEnc) (j := 30)
    (a := 69) (b := 141) (len := 147)
    (G := ![[[0], [1], [2]], [[0]], [[0]], [[0]]])
    (R := ![(chunksPart lg00Cert.weight 128 106 [lg00FullCh_p30_0_0, lg00FullCh_p30_0_1,
      lg00FullCh_p30_0_2, lg00FullCh_p30_0_3, lg00FullCh_p30_0_4, lg00FullCh_p30_0_5,
      lg00FullCh_p30_0_6, lg00FullCh_p30_0_7]), ([], 0), ([], 0), ([], 0)])
    (by decide +kernel)
    (forall_fin4 lg00FullCv_p30_0 lg00FullCv_p30_1 lg00FullCv_p30_2 lg00FullCv_p30_3)
    (forall_fin4 (AllP.mem (AllP.cons lg00FullPg_p30_0_0 (AllP.cons lg00FullPg_p30_0_1 (AllP.cons
      lg00FullPg_p30_0_2 AllP.nil)))) (AllP.mem (AllP.cons lg00FullPg_p30_1_0 AllP.nil)) (AllP.mem
      (AllP.cons lg00FullPg_p30_2_0 AllP.nil)) (AllP.mem (AllP.cons lg00FullPg_p30_3_0 AllP.nil)))
    (forall_fin4 lg00FullPrt_p30_0 lg00FullPrt_p30_1 lg00FullPrt_p30_2 lg00FullPrt_p30_3)
    lg00FullSv_30

end KAM.LG00Cert
