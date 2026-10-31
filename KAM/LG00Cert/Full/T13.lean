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
public import KAM.LG00Cert.Full.D0
public import KAM.LG00Cert.Full.T11
public import KAM.LG00Cert.Full.T12
public import KAM.LG00Cert.Kernel.PlanSplit
public import KAM.LG00Cert.Kernel.SegFast
public import KAM.LG00Cert.Kernel.WitMemo
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Full stage, module 13 (generated)

Pieces: Sv12 (decide), S12 (segment), S13 (segment).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00FullSv_12 :
    partsSegOk lg00CkptFull lg00Jet.prog.ops lg00Cert.weight lg00Cert.cfgFull 12 64 62
      ![(chunksPart lg00Cert.weight 128 90 [lg00FullCh_p12_0_0, lg00FullCh_p12_0_1,
      lg00FullCh_p12_0_2, lg00FullCh_p12_0_3, lg00FullCh_p12_0_4, lg00FullCh_p12_0_5]), ([], 0),
      ([], 0), ([], 0)] = true := by
  decide +kernel

theorem lg00SegFull_12 :
    lg00CkptFull.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight
      lg00Cert.cfgFull lg00Cert.piEnc 12 = true :=
  segOk_of_partsSegOk (C := lg00CkptFull) (n := 2) (ops := lg00Jet.prog.ops)
    (K := lg00Cert.emb) (wit := lg00Cert.wit) (W := lg00Cert.weight)
    (cfg := lg00Cert.cfgFull) (pe := lg00Cert.piEnc) (j := 12)
    (a := 64) (b := 62) (len := 66)
    (G := ![[[0, 1, 2]], [[0]], [[0]], [[0]]])
    (R := ![(chunksPart lg00Cert.weight 128 90 [lg00FullCh_p12_0_0, lg00FullCh_p12_0_1,
      lg00FullCh_p12_0_2, lg00FullCh_p12_0_3, lg00FullCh_p12_0_4, lg00FullCh_p12_0_5]), ([], 0),
      ([], 0), ([], 0)])
    (by decide +kernel)
    (forall_fin4 lg00FullCv_p12_0 lg00FullCv_p12_1 lg00FullCv_p12_2 lg00FullCv_p12_3)
    (forall_fin4 (AllP.mem (AllP.cons lg00FullPg_p12_0_0 AllP.nil)) (AllP.mem (AllP.cons
      lg00FullPg_p12_1_0 AllP.nil)) (AllP.mem (AllP.cons lg00FullPg_p12_2_0 AllP.nil)) (AllP.mem
      (AllP.cons lg00FullPg_p12_3_0 AllP.nil)))
    (forall_fin4 lg00FullPrt_p12_0 lg00FullPrt_p12_1 lg00FullPrt_p12_2 lg00FullPrt_p12_3)
    lg00FullSv_12

theorem lg00SegFull_13 :
    lg00CkptFull.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight
      lg00Cert.cfgFull lg00Cert.piEnc 13 = true := by
  rw [segOk_eq_fast]
  decide +kernel

end KAM.LG00Cert
