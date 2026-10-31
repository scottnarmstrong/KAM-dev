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
public import KAM.LG00Cert.Kernel.PlanSplit
public import KAM.LG00Cert.Kernel.SegFast
public import KAM.LG00Cert.Kernel.WitMemo
public import KAM.LG00Cert.Low.Ckpt
public import KAM.LG00Cert.Low.D2
public import KAM.LG00Cert.Low.D3
public import KAM.LG00Cert.Low.T158
public import KAM.LG00Cert.Low.T159
public import KAM.LG00Cert.Low.T160
public import KAM.LG00Cert.Low.T161
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Low stage, module 162 (generated)

Pieces: Rp86_3 (part), Sv86 (decide), S86 (segment).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00LowPrt_p86_3 :
    realPart lg00Cert.weight lg00Cert.cfgLow [0, 381]
      ((lg00CkptLow.slotPair lg00Cert.weight 344).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 376).1.poly)
      3 = some ([], 0) := by
  decide +kernel

theorem lg00LowSv_86 :
    partsSegOk lg00CkptLow lg00Jet.prog.ops lg00Cert.weight lg00Cert.cfgLow 86 344 376 ![([], 0),
      ([], 0), (chunksPart lg00Cert.weight 128 83 [lg00LowCh_p86_2_0, lg00LowCh_p86_2_1,
      lg00LowCh_p86_2_2, lg00LowCh_p86_2_3, lg00LowCh_p86_2_4]), ([], 0)] = true := by
  decide +kernel

theorem lg00SegLow_86 :
    lg00CkptLow.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00Cert.cfgLow
      lg00Cert.piEnc 86 = true :=
  segOk_of_partsSegOk (C := lg00CkptLow) (n := 2) (ops := lg00Jet.prog.ops)
    (K := lg00Cert.emb) (wit := lg00Cert.wit) (W := lg00Cert.weight)
    (cfg := lg00Cert.cfgLow) (pe := lg00Cert.piEnc) (j := 86)
    (a := 344) (b := 376) (len := 381)
    (G := ![[[0]], [[0]], [[0], [1], [2]], [[0]]])
    (R := ![([], 0), ([], 0), (chunksPart lg00Cert.weight 128 83 [lg00LowCh_p86_2_0,
      lg00LowCh_p86_2_1, lg00LowCh_p86_2_2, lg00LowCh_p86_2_3, lg00LowCh_p86_2_4]), ([], 0)])
    (by decide +kernel)
    (forall_fin4 lg00LowCv_p86_0 lg00LowCv_p86_1 lg00LowCv_p86_2 lg00LowCv_p86_3)
    (forall_fin4 (AllP.mem (AllP.cons lg00LowPg_p86_0_0 AllP.nil)) (AllP.mem (AllP.cons
      lg00LowPg_p86_1_0 AllP.nil)) (AllP.mem (AllP.cons lg00LowPg_p86_2_0 (AllP.cons
      lg00LowPg_p86_2_1 (AllP.cons lg00LowPg_p86_2_2 AllP.nil)))) (AllP.mem (AllP.cons
      lg00LowPg_p86_3_0 AllP.nil)))
    (forall_fin4 lg00LowPrt_p86_0 lg00LowPrt_p86_1 lg00LowPrt_p86_2 lg00LowPrt_p86_3)
    lg00LowSv_86

end KAM.LG00Cert
