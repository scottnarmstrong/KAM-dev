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
public import KAM.LG00Cert.Full.D7
public import KAM.LG00Cert.Full.D8
public import KAM.LG00Cert.Full.T173
public import KAM.LG00Cert.Full.T174
public import KAM.LG00Cert.Kernel.PlanSplit
public import KAM.LG00Cert.Kernel.SegFast
public import KAM.LG00Cert.Kernel.WitMemo
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Full stage, module 175 (generated)

Pieces: Rp185_2 (part), Cvp185_3 (decide), Gp185_3_0 (group), Rp185_3 (part), Sv185 (decide), S185
  (segment), Cvp186_0 (decide), Gp186_0_0 (group), Rp186_0 (part), Cvp186_1 (decide), Gp186_1_0
  (group), Rp186_1 (part), Cvp186_2 (decide), Gp186_2_0 (group), Cp186_2_0 (chunk).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00FullPrt_p185_2 :
    realPart lg00Cert.weight lg00Cert.cfgFull [0, 1500]
      ((lg00CkptFull.slotPair lg00Cert.weight 849).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 1485).1.poly)
      2 = some ([], 0) := by
  decide +kernel

theorem lg00FullCv_p185_3 :
    coverOk lg00Cert.cfgFull [0, 1500] 3 [[0]] = true := by
  decide +kernel

theorem lg00FullPg_p185_3_0 :
    groupOk lg00Cert.cfgFull [0, 1500]
      ((lg00CkptFull.slotPair lg00Cert.weight 849).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 1485).1.poly)
      3 [0] = true := by
  decide +kernel

theorem lg00FullPrt_p185_3 :
    realPart lg00Cert.weight lg00Cert.cfgFull [0, 1500]
      ((lg00CkptFull.slotPair lg00Cert.weight 849).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 1485).1.poly)
      3 = some ([], 0) := by
  decide +kernel

theorem lg00FullSv_185 :
    partsSegOk lg00CkptFull lg00Jet.prog.ops lg00Cert.weight lg00Cert.cfgFull 185 849 1485
      ![(chunksPart lg00Cert.weight 128 115 [lg00FullCh_p185_0_0, lg00FullCh_p185_0_1,
      lg00FullCh_p185_0_2, lg00FullCh_p185_0_3, lg00FullCh_p185_0_4, lg00FullCh_p185_0_5,
      lg00FullCh_p185_0_6, lg00FullCh_p185_0_7, lg00FullCh_p185_0_8]), ([], 0), ([], 0), ([], 0)] =
      true := by
  decide +kernel

theorem lg00SegFull_185 :
    lg00CkptFull.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight
      lg00Cert.cfgFull lg00Cert.piEnc 185 = true :=
  segOk_of_partsSegOk (C := lg00CkptFull) (n := 2) (ops := lg00Jet.prog.ops)
    (K := lg00Cert.emb) (wit := lg00Cert.wit) (W := lg00Cert.weight)
    (cfg := lg00Cert.cfgFull) (pe := lg00Cert.piEnc) (j := 185)
    (a := 849) (b := 1485) (len := 1500)
    (G := ![[[0, 1, 2]], [[0]], [[0]], [[0]]])
    (R := ![(chunksPart lg00Cert.weight 128 115 [lg00FullCh_p185_0_0, lg00FullCh_p185_0_1,
      lg00FullCh_p185_0_2, lg00FullCh_p185_0_3, lg00FullCh_p185_0_4, lg00FullCh_p185_0_5,
      lg00FullCh_p185_0_6, lg00FullCh_p185_0_7, lg00FullCh_p185_0_8]), ([], 0), ([], 0), ([], 0)])
    (by decide +kernel)
    (forall_fin4 lg00FullCv_p185_0 lg00FullCv_p185_1 lg00FullCv_p185_2 lg00FullCv_p185_3)
    (forall_fin4 (AllP.mem (AllP.cons lg00FullPg_p185_0_0 AllP.nil)) (AllP.mem (AllP.cons
      lg00FullPg_p185_1_0 AllP.nil)) (AllP.mem (AllP.cons lg00FullPg_p185_2_0 AllP.nil)) (AllP.mem
      (AllP.cons lg00FullPg_p185_3_0 AllP.nil)))
    (forall_fin4 lg00FullPrt_p185_0 lg00FullPrt_p185_1 lg00FullPrt_p185_2 lg00FullPrt_p185_3)
    lg00FullSv_185

theorem lg00FullCv_p186_0 :
    coverOk lg00Cert.cfgFull [0, 1501] 0 [[0]] = true := by
  decide +kernel

theorem lg00FullPg_p186_0_0 :
    groupOk lg00Cert.cfgFull [0, 1501]
      ((lg00CkptFull.slotPair lg00Cert.weight 849).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 1486).1.poly)
      0 [0] = true := by
  decide +kernel

theorem lg00FullPrt_p186_0 :
    realPart lg00Cert.weight lg00Cert.cfgFull [0, 1501]
      ((lg00CkptFull.slotPair lg00Cert.weight 849).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 1486).1.poly)
      0 = some ([], 0) := by
  decide +kernel

theorem lg00FullCv_p186_1 :
    coverOk lg00Cert.cfgFull [0, 1501] 1 [[0]] = true := by
  decide +kernel

theorem lg00FullPg_p186_1_0 :
    groupOk lg00Cert.cfgFull [0, 1501]
      ((lg00CkptFull.slotPair lg00Cert.weight 849).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 1486).1.poly)
      1 [0] = true := by
  decide +kernel

theorem lg00FullPrt_p186_1 :
    realPart lg00Cert.weight lg00Cert.cfgFull [0, 1501]
      ((lg00CkptFull.slotPair lg00Cert.weight 849).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 1486).1.poly)
      1 = some ([], 0) := by
  decide +kernel

theorem lg00FullCv_p186_2 :
    coverOk lg00Cert.cfgFull [0, 1501] 2 [[0, 1, 2]] = true := by
  decide +kernel

theorem lg00FullPg_p186_2_0 :
    groupOk lg00Cert.cfgFull [0, 1501]
      ((lg00CkptFull.slotPair lg00Cert.weight 849).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 1486).1.poly)
      2 [0, 1, 2] = true := by
  decide +kernel

theorem lg00FullCk_p186_2_0 :
    chunkOk lg00Cert.cfgFull lg00Cert.weight [0, 1501] 2 115 0 lg00FullCh_p186_2_0 = true := by
  decide +kernel

end KAM.LG00Cert
