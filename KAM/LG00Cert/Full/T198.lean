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
public import KAM.LG00Cert.Full.D3
public import KAM.LG00Cert.Full.T190
public import KAM.LG00Cert.Full.T191
public import KAM.LG00Cert.Full.T194
public import KAM.LG00Cert.Full.T197
public import KAM.LG00Cert.Kernel.PlanSplit
public import KAM.LG00Cert.Kernel.SegFast
public import KAM.LG00Cert.Kernel.WitMemo
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Full stage, module 198 (generated)

Pieces: Sv63 (decide), S63 (segment), Cvp64_0 (decide).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00FullSv_63 :
    partsSegOk lg00CkptFull lg00Jet.prog.ops lg00Cert.weight lg00Cert.cfgFull 63 186 306 ![([], 0),
      ([], 0), (chunksPart lg00Cert.weight 128 116 [lg00FullCh_p63_2_0, lg00FullCh_p63_2_1,
      lg00FullCh_p63_2_2, lg00FullCh_p63_2_3, lg00FullCh_p63_2_4, lg00FullCh_p63_2_5,
      lg00FullCh_p63_2_6, lg00FullCh_p63_2_7, lg00FullCh_p63_2_8]), ([], 0)] = true := by
  decide +kernel

theorem lg00SegFull_63 :
    lg00CkptFull.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight
      lg00Cert.cfgFull lg00Cert.piEnc 63 = true :=
  segOk_of_partsSegOk (C := lg00CkptFull) (n := 2) (ops := lg00Jet.prog.ops)
    (K := lg00Cert.emb) (wit := lg00Cert.wit) (W := lg00Cert.weight)
    (cfg := lg00Cert.cfgFull) (pe := lg00Cert.piEnc) (j := 63)
    (a := 186) (b := 306) (len := 310)
    (G := ![[[0]], [[0]], [[0, 1, 2]], [[0]]])
    (R := ![([], 0), ([], 0), (chunksPart lg00Cert.weight 128 116 [lg00FullCh_p63_2_0,
      lg00FullCh_p63_2_1, lg00FullCh_p63_2_2, lg00FullCh_p63_2_3, lg00FullCh_p63_2_4,
      lg00FullCh_p63_2_5, lg00FullCh_p63_2_6, lg00FullCh_p63_2_7, lg00FullCh_p63_2_8]), ([], 0)])
    (by decide +kernel)
    (forall_fin4 lg00FullCv_p63_0 lg00FullCv_p63_1 lg00FullCv_p63_2 lg00FullCv_p63_3)
    (forall_fin4 (AllP.mem (AllP.cons lg00FullPg_p63_0_0 AllP.nil)) (AllP.mem (AllP.cons
      lg00FullPg_p63_1_0 AllP.nil)) (AllP.mem (AllP.cons lg00FullPg_p63_2_0 AllP.nil)) (AllP.mem
      (AllP.cons lg00FullPg_p63_3_0 AllP.nil)))
    (forall_fin4 lg00FullPrt_p63_0 lg00FullPrt_p63_1 lg00FullPrt_p63_2 lg00FullPrt_p63_3)
    lg00FullSv_63

theorem lg00FullCv_p64_0 :
    coverOk lg00Cert.cfgFull [0, 311] 0 [[0], [1], [2]] = true := by
  decide +kernel

end KAM.LG00Cert
