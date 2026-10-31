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
public import KAM.LG00Cert.Low.D1
public import KAM.LG00Cert.Low.T69
public import KAM.LG00Cert.Low.T70
public import KAM.LG00Cert.Low.T71
public import KAM.LG00Cert.Low.T72
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Low stage, module 73 (generated)

Pieces: Rp37_3 (part), Sv37 (decide), S37 (segment).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00LowPrt_p37_3 :
    realPart lg00Cert.weight lg00Cert.cfgLow [0, 150]
      ((lg00CkptLow.slotPair lg00Cert.weight 69).1.poly)
      ((lg00CkptLow.slotPair lg00Cert.weight 142).1.poly)
      3 = some ([], 0) := by
  decide +kernel

theorem lg00LowSv_37 :
    partsSegOk lg00CkptLow lg00Jet.prog.ops lg00Cert.weight lg00Cert.cfgLow 37 69 142 ![([], 0),
      ([], 0), (chunksPart lg00Cert.weight 128 83 [lg00LowCh_p37_2_0, lg00LowCh_p37_2_1,
      lg00LowCh_p37_2_2, lg00LowCh_p37_2_3, lg00LowCh_p37_2_4]), ([], 0)] = true := by
  decide +kernel

theorem lg00SegLow_37 :
    lg00CkptLow.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00Cert.cfgLow
      lg00Cert.piEnc 37 = true :=
  segOk_of_partsSegOk (C := lg00CkptLow) (n := 2) (ops := lg00Jet.prog.ops)
    (K := lg00Cert.emb) (wit := lg00Cert.wit) (W := lg00Cert.weight)
    (cfg := lg00Cert.cfgLow) (pe := lg00Cert.piEnc) (j := 37)
    (a := 69) (b := 142) (len := 150)
    (G := ![[[0]], [[0]], [[0], [1], [2]], [[0]]])
    (R := ![([], 0), ([], 0), (chunksPart lg00Cert.weight 128 83 [lg00LowCh_p37_2_0,
      lg00LowCh_p37_2_1, lg00LowCh_p37_2_2, lg00LowCh_p37_2_3, lg00LowCh_p37_2_4]), ([], 0)])
    (by decide +kernel)
    (forall_fin4 lg00LowCv_p37_0 lg00LowCv_p37_1 lg00LowCv_p37_2 lg00LowCv_p37_3)
    (forall_fin4 (AllP.mem (AllP.cons lg00LowPg_p37_0_0 AllP.nil)) (AllP.mem (AllP.cons
      lg00LowPg_p37_1_0 AllP.nil)) (AllP.mem (AllP.cons lg00LowPg_p37_2_0 (AllP.cons
      lg00LowPg_p37_2_1 (AllP.cons lg00LowPg_p37_2_2 AllP.nil)))) (AllP.mem (AllP.cons
      lg00LowPg_p37_3_0 AllP.nil)))
    (forall_fin4 lg00LowPrt_p37_0 lg00LowPrt_p37_1 lg00LowPrt_p37_2 lg00LowPrt_p37_3)
    lg00LowSv_37

end KAM.LG00Cert
