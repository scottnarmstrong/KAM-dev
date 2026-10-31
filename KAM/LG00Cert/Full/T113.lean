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
public import KAM.LG00Cert.Full.D6
public import KAM.LG00Cert.Full.T111
public import KAM.LG00Cert.Full.T112
public import KAM.LG00Cert.Kernel.PlanSplit
public import KAM.LG00Cert.Kernel.SegFast
public import KAM.LG00Cert.Kernel.WitMemo
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Full stage, module 113 (generated)

Pieces: S116 (segment), S117 (segment).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00SegFull_116 :
    lg00CkptFull.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight
      lg00Cert.cfgFull lg00Cert.piEnc 116 = true :=
  segOk_of_partsSegOk (C := lg00CkptFull) (n := 2) (ops := lg00Jet.prog.ops)
    (K := lg00Cert.emb) (wit := lg00Cert.wit) (W := lg00Cert.weight)
    (cfg := lg00Cert.cfgFull) (pe := lg00Cert.piEnc) (j := 116)
    (a := 407) (b := 728) (len := 747)
    (G := ![[[0, 1, 2]], [[0]], [[0]], [[0]]])
    (R := ![(chunksPart lg00Cert.weight 128 103 [lg00FullCh_p116_0_0, lg00FullCh_p116_0_1,
      lg00FullCh_p116_0_2, lg00FullCh_p116_0_3, lg00FullCh_p116_0_4, lg00FullCh_p116_0_5,
      lg00FullCh_p116_0_6, lg00FullCh_p116_0_7]), ([], 0), ([], 0), ([], 0)])
    (by decide +kernel)
    (forall_fin4 lg00FullCv_p116_0 lg00FullCv_p116_1 lg00FullCv_p116_2 lg00FullCv_p116_3)
    (forall_fin4 (AllP.mem (AllP.cons lg00FullPg_p116_0_0 AllP.nil)) (AllP.mem (AllP.cons
      lg00FullPg_p116_1_0 AllP.nil)) (AllP.mem (AllP.cons lg00FullPg_p116_2_0 AllP.nil)) (AllP.mem
      (AllP.cons lg00FullPg_p116_3_0 AllP.nil)))
    (forall_fin4 lg00FullPrt_p116_0 lg00FullPrt_p116_1 lg00FullPrt_p116_2 lg00FullPrt_p116_3)
    lg00FullSv_116

theorem lg00SegFull_117 :
    lg00CkptFull.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight
      lg00Cert.cfgFull lg00Cert.piEnc 117 = true := by
  rw [segOk_eq_fast]
  decide +kernel

end KAM.LG00Cert
