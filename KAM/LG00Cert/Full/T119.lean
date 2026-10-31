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
public import KAM.LG00Cert.Full.T117
public import KAM.LG00Cert.Full.T118
public import KAM.LG00Cert.Kernel.PlanSplit
public import KAM.LG00Cert.Kernel.SegFast
public import KAM.LG00Cert.Kernel.WitMemo
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Full stage, module 119 (generated)

Pieces: Gp124_2_0 (group), Rp124_2 (part), Cvp124_3 (decide), Gp124_3_0 (group), Rp124_3 (part),
  Sv124 (decide), S124 (segment), S125 (segment), Cvp126_0 (decide).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00FullPg_p124_2_0 :
    groupOk lg00Cert.cfgFull [0, 849]
      ((lg00CkptFull.slotPair lg00Cert.weight 831).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 842).1.poly)
      2 [0] = true := by
  decide +kernel

theorem lg00FullPrt_p124_2 :
    realPart lg00Cert.weight lg00Cert.cfgFull [0, 849]
      ((lg00CkptFull.slotPair lg00Cert.weight 831).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 842).1.poly)
      2 = some ([], 0) := by
  decide +kernel

theorem lg00FullCv_p124_3 :
    coverOk lg00Cert.cfgFull [0, 849] 3 [[0]] = true := by
  decide +kernel

theorem lg00FullPg_p124_3_0 :
    groupOk lg00Cert.cfgFull [0, 849]
      ((lg00CkptFull.slotPair lg00Cert.weight 831).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 842).1.poly)
      3 [0] = true := by
  decide +kernel

theorem lg00FullPrt_p124_3 :
    realPart lg00Cert.weight lg00Cert.cfgFull [0, 849]
      ((lg00CkptFull.slotPair lg00Cert.weight 831).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 842).1.poly)
      3 = some ([], 0) := by
  decide +kernel

theorem lg00FullSv_124 :
    partsSegOk lg00CkptFull lg00Jet.prog.ops lg00Cert.weight lg00Cert.cfgFull 124 831 842
      ![(chunksPart lg00Cert.weight 128 103 [lg00FullCh_p124_0_0, lg00FullCh_p124_0_1,
      lg00FullCh_p124_0_2, lg00FullCh_p124_0_3, lg00FullCh_p124_0_4, lg00FullCh_p124_0_5,
      lg00FullCh_p124_0_6, lg00FullCh_p124_0_7]), ([], 0), ([], 0), ([], 0)] = true := by
  decide +kernel

theorem lg00SegFull_124 :
    lg00CkptFull.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight
      lg00Cert.cfgFull lg00Cert.piEnc 124 = true :=
  segOk_of_partsSegOk (C := lg00CkptFull) (n := 2) (ops := lg00Jet.prog.ops)
    (K := lg00Cert.emb) (wit := lg00Cert.wit) (W := lg00Cert.weight)
    (cfg := lg00Cert.cfgFull) (pe := lg00Cert.piEnc) (j := 124)
    (a := 831) (b := 842) (len := 849)
    (G := ![[[0, 1, 2]], [[0]], [[0]], [[0]]])
    (R := ![(chunksPart lg00Cert.weight 128 103 [lg00FullCh_p124_0_0, lg00FullCh_p124_0_1,
      lg00FullCh_p124_0_2, lg00FullCh_p124_0_3, lg00FullCh_p124_0_4, lg00FullCh_p124_0_5,
      lg00FullCh_p124_0_6, lg00FullCh_p124_0_7]), ([], 0), ([], 0), ([], 0)])
    (by decide +kernel)
    (forall_fin4 lg00FullCv_p124_0 lg00FullCv_p124_1 lg00FullCv_p124_2 lg00FullCv_p124_3)
    (forall_fin4 (AllP.mem (AllP.cons lg00FullPg_p124_0_0 AllP.nil)) (AllP.mem (AllP.cons
      lg00FullPg_p124_1_0 AllP.nil)) (AllP.mem (AllP.cons lg00FullPg_p124_2_0 AllP.nil)) (AllP.mem
      (AllP.cons lg00FullPg_p124_3_0 AllP.nil)))
    (forall_fin4 lg00FullPrt_p124_0 lg00FullPrt_p124_1 lg00FullPrt_p124_2 lg00FullPrt_p124_3)
    lg00FullSv_124

theorem lg00SegFull_125 :
    lg00CkptFull.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight
      lg00Cert.cfgFull lg00Cert.piEnc 125 = true := by
  rw [segOk_eq_fast]
  decide +kernel

theorem lg00FullCv_p126_0 :
    coverOk lg00Cert.cfgFull [0, 851] 0 [[0, 1, 2]] = true := by
  decide +kernel

end KAM.LG00Cert
