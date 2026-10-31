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
public import KAM.LG00Cert.Low.D25
public import KAM.LG00Cert.Low.T1757
public import KAM.LG00Cert.Low.T1758
public import KAM.LG00Cert.Low.T1759
public import KAM.LG00Cert.Low.T1760
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Low stage, module 1761 (generated)

Pieces: Sv1104 (decide), S1104 (segment), Cvp1105_0 (decide), Gp1105_0_0 (group).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00LowSv_1104 :
    partsSegOk lg00CkptLow lg00Jet.prog.ops lg00Cert.weight lg00Cert.cfgLow 1104 2807 7202
      ![(chunksPart lg00Cert.weight 128 75 [lg00LowCh_p1104_0_0, lg00LowCh_p1104_0_1,
      lg00LowCh_p1104_0_2, lg00LowCh_p1104_0_3]), ([], 0), ([], 0), ([], 0)] = true := by
  decide +kernel

theorem lg00SegLow_1104 :
    lg00CkptLow.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00Cert.cfgLow
      lg00Cert.piEnc 1104 = true :=
  segOk_of_partsSegOk (C := lg00CkptLow) (n := 2) (ops := lg00Jet.prog.ops)
    (K := lg00Cert.emb) (wit := lg00Cert.wit) (W := lg00Cert.weight)
    (cfg := lg00Cert.cfgLow) (pe := lg00Cert.piEnc) (j := 1104)
    (a := 2807) (b := 7202) (len := 7239)
    (G := ![[[0], [1]], [[0]], [[0]], [[0]]])
    (R := ![(chunksPart lg00Cert.weight 128 75 [lg00LowCh_p1104_0_0, lg00LowCh_p1104_0_1,
      lg00LowCh_p1104_0_2, lg00LowCh_p1104_0_3]), ([], 0), ([], 0), ([], 0)])
    (by decide +kernel)
    (forall_fin4 lg00LowCv_p1104_0 lg00LowCv_p1104_1 lg00LowCv_p1104_2 lg00LowCv_p1104_3)
    (forall_fin4 (AllP.mem (AllP.cons lg00LowPg_p1104_0_0 (AllP.cons lg00LowPg_p1104_0_1
      AllP.nil))) (AllP.mem (AllP.cons lg00LowPg_p1104_1_0 AllP.nil)) (AllP.mem (AllP.cons
      lg00LowPg_p1104_2_0 AllP.nil)) (AllP.mem (AllP.cons lg00LowPg_p1104_3_0 AllP.nil)))
    (forall_fin4 lg00LowPrt_p1104_0 lg00LowPrt_p1104_1 lg00LowPrt_p1104_2 lg00LowPrt_p1104_3)
    lg00LowSv_1104

theorem lg00LowCv_p1105_0 :
    coverOk lg00Cert.cfgLow [0, 7240] 0 [[0]] = true := by
  decide +kernel

theorem lg00LowPg_p1105_0_0 :
    groupOk lg00Cert.cfgLow [0, 7240]
      ((lg00CkptLow.slotPair lg00Cert.weight 2808).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 7198).1.poly)
      0 [0] = true := by
  decide +kernel

end KAM.LG00Cert
