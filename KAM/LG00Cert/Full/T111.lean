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
public import KAM.LG00Cert.Full.T109
public import KAM.LG00Cert.Full.T110
public import KAM.LG00Cert.Kernel.PlanSplit
public import KAM.LG00Cert.Kernel.SegFast
public import KAM.LG00Cert.Kernel.WitMemo
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Full stage, module 111 (generated)

Pieces: Gp115_2_0 (group), Rp115_2 (part), Cvp115_3 (decide), Gp115_3_0 (group), Rp115_3 (part),
  Sv115 (decide), S115 (segment), Cvp116_0 (decide), Gp116_0_0 (group), Cp116_0_0 (chunk),
  Cp116_0_1 (chunk), Cp116_0_2 (chunk), Cp116_0_3 (chunk).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00FullPg_p115_2_0 :
    groupOk lg00Cert.cfgFull [0, 746]
      ((lg00CkptFull.slotPair lg00Cert.weight 406).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 728).1.poly)
      2 [0] = true := by
  decide +kernel

theorem lg00FullPrt_p115_2 :
    realPart lg00Cert.weight lg00Cert.cfgFull [0, 746]
      ((lg00CkptFull.slotPair lg00Cert.weight 406).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 728).1.poly)
      2 = some ([], 0) := by
  decide +kernel

theorem lg00FullCv_p115_3 :
    coverOk lg00Cert.cfgFull [0, 746] 3 [[0]] = true := by
  decide +kernel

theorem lg00FullPg_p115_3_0 :
    groupOk lg00Cert.cfgFull [0, 746]
      ((lg00CkptFull.slotPair lg00Cert.weight 406).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 728).1.poly)
      3 [0] = true := by
  decide +kernel

theorem lg00FullPrt_p115_3 :
    realPart lg00Cert.weight lg00Cert.cfgFull [0, 746]
      ((lg00CkptFull.slotPair lg00Cert.weight 406).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 728).1.poly)
      3 = some ([], 0) := by
  decide +kernel

theorem lg00FullSv_115 :
    partsSegOk lg00CkptFull lg00Jet.prog.ops lg00Cert.weight lg00Cert.cfgFull 115 406 728
      ![(chunksPart lg00Cert.weight 128 103 [lg00FullCh_p115_0_0, lg00FullCh_p115_0_1,
      lg00FullCh_p115_0_2, lg00FullCh_p115_0_3, lg00FullCh_p115_0_4, lg00FullCh_p115_0_5,
      lg00FullCh_p115_0_6, lg00FullCh_p115_0_7]), ([], 0), ([], 0), ([], 0)] = true := by
  decide +kernel

theorem lg00SegFull_115 :
    lg00CkptFull.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight
      lg00Cert.cfgFull lg00Cert.piEnc 115 = true :=
  segOk_of_partsSegOk (C := lg00CkptFull) (n := 2) (ops := lg00Jet.prog.ops)
    (K := lg00Cert.emb) (wit := lg00Cert.wit) (W := lg00Cert.weight)
    (cfg := lg00Cert.cfgFull) (pe := lg00Cert.piEnc) (j := 115)
    (a := 406) (b := 728) (len := 746)
    (G := ![[[0, 1, 2]], [[0]], [[0]], [[0]]])
    (R := ![(chunksPart lg00Cert.weight 128 103 [lg00FullCh_p115_0_0, lg00FullCh_p115_0_1,
      lg00FullCh_p115_0_2, lg00FullCh_p115_0_3, lg00FullCh_p115_0_4, lg00FullCh_p115_0_5,
      lg00FullCh_p115_0_6, lg00FullCh_p115_0_7]), ([], 0), ([], 0), ([], 0)])
    (by decide +kernel)
    (forall_fin4 lg00FullCv_p115_0 lg00FullCv_p115_1 lg00FullCv_p115_2 lg00FullCv_p115_3)
    (forall_fin4 (AllP.mem (AllP.cons lg00FullPg_p115_0_0 AllP.nil)) (AllP.mem (AllP.cons
      lg00FullPg_p115_1_0 AllP.nil)) (AllP.mem (AllP.cons lg00FullPg_p115_2_0 AllP.nil)) (AllP.mem
      (AllP.cons lg00FullPg_p115_3_0 AllP.nil)))
    (forall_fin4 lg00FullPrt_p115_0 lg00FullPrt_p115_1 lg00FullPrt_p115_2 lg00FullPrt_p115_3)
    lg00FullSv_115

theorem lg00FullCv_p116_0 :
    coverOk lg00Cert.cfgFull [0, 747] 0 [[0, 1, 2]] = true := by
  decide +kernel

theorem lg00FullPg_p116_0_0 :
    groupOk lg00Cert.cfgFull [0, 747]
      ((lg00CkptFull.slotPair lg00Cert.weight 407).1.poly)
      ((lg00CkptFull.slotPair lg00Cert.weight 728).1.poly)
      0 [0, 1, 2] = true := by
  decide +kernel

theorem lg00FullCk_p116_0_0 :
    chunkOk lg00Cert.cfgFull lg00Cert.weight [0, 747] 0 103 0 lg00FullCh_p116_0_0 = true := by
  decide +kernel

theorem lg00FullCk_p116_0_1 :
    chunkOk lg00Cert.cfgFull lg00Cert.weight [0, 747] 0 103 1500 lg00FullCh_p116_0_1 = true := by
  decide +kernel

theorem lg00FullCk_p116_0_2 :
    chunkOk lg00Cert.cfgFull lg00Cert.weight [0, 747] 0 103 3000 lg00FullCh_p116_0_2 = true := by
  decide +kernel

theorem lg00FullCk_p116_0_3 :
    chunkOk lg00Cert.cfgFull lg00Cert.weight [0, 747] 0 103 4500 lg00FullCh_p116_0_3 = true := by
  decide +kernel

end KAM.LG00Cert
