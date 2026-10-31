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
public import KAM.LG00Cert.Low.T138
public import KAM.LG00Cert.Low.T139
public import KAM.LG00Cert.Low.T140
public import KAM.LG00Cert.Low.T141
public import KAM.LG00Cert.Low.T142
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Low stage, module 143 (generated)

Pieces: Sv75 (decide), S75 (segment).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00LowSv_75 :
    partsSegOk lg00CkptLow lg00Jet.prog.ops lg00Cert.weight lg00Cert.cfgLow 75 194 305
      ![(chunksPart lg00Cert.weight 128 84 [lg00LowCh_p75_0_0, lg00LowCh_p75_0_1,
      lg00LowCh_p75_0_2, lg00LowCh_p75_0_3, lg00LowCh_p75_0_4]), ([], 0), ([], 0), ([], 0)] = true
    := by
  decide +kernel

theorem lg00SegLow_75 :
    lg00CkptLow.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00Cert.cfgLow
      lg00Cert.piEnc 75 = true :=
  segOk_of_partsSegOk (C := lg00CkptLow) (n := 2) (ops := lg00Jet.prog.ops)
    (K := lg00Cert.emb) (wit := lg00Cert.wit) (W := lg00Cert.weight)
    (cfg := lg00Cert.cfgLow) (pe := lg00Cert.piEnc) (j := 75)
    (a := 194) (b := 305) (len := 315)
    (G := ![[[0], [1], [2]], [[0]], [[0]], [[0]]])
    (R := ![(chunksPart lg00Cert.weight 128 84 [lg00LowCh_p75_0_0, lg00LowCh_p75_0_1,
      lg00LowCh_p75_0_2, lg00LowCh_p75_0_3, lg00LowCh_p75_0_4]), ([], 0), ([], 0), ([], 0)])
    (by decide +kernel)
    (forall_fin4 lg00LowCv_p75_0 lg00LowCv_p75_1 lg00LowCv_p75_2 lg00LowCv_p75_3)
    (forall_fin4 (AllP.mem (AllP.cons lg00LowPg_p75_0_0 (AllP.cons lg00LowPg_p75_0_1 (AllP.cons
      lg00LowPg_p75_0_2 AllP.nil)))) (AllP.mem (AllP.cons lg00LowPg_p75_1_0 AllP.nil)) (AllP.mem
      (AllP.cons lg00LowPg_p75_2_0 AllP.nil)) (AllP.mem (AllP.cons lg00LowPg_p75_3_0 AllP.nil)))
    (forall_fin4 lg00LowPrt_p75_0 lg00LowPrt_p75_1 lg00LowPrt_p75_2 lg00LowPrt_p75_3)
    lg00LowSv_75

end KAM.LG00Cert
